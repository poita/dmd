/**
 * Fast backend kernel: layout, live intervals, linear-scan register
 * allocation and x86-64 emission, and writing the result to the object file.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/x64.d, backend/kern/x64.d)
 */

module dmd.backend.kern.x64;

import core.stdc.string : memmove;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.cg : tls_get_addr_sym, cseg;
import dmd.backend.code;
import dmd.backend.global;
import dmd.backend.obj;
import dmd.backend.symbol;
import dmd.backend.ty : mTYvolatile;
import dmd.backend.x86.code_x86 : CF;
import dmd.backend.x86.cgcod : cgstate;
import dmd.backend.dwarfdbginf : dwarf_CFA_set_loc, dwarf_CFA_set_reg_offset, dwarf_CFA_offset;

import dmd.backend.kern.ssa;
import dmd.backend.kern.lower;

nothrow:

private:

enum : ubyte { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, NOREG = 0xFF }
// rax, rcx, rdx and r11 are scratch (never allocated); xmm14 and xmm15 (registers 30 and 31) are scratch
enum uint gpCallerSaved = (1 << RSI) | (1 << RDI) | (1 << R8) | (1 << R9) | (1 << R10);
enum uint gpCalleeSaved = (1 << RBX) | (1 << RBP) | (1 << R12) | (1 << R13) | (1 << R14) | (1 << R15);
enum uint xmmAlloc = 0x3FFF;
enum X14 = 30, X15 = 31;

struct Reloc { uint at; void* sym; int addend; ubyte kind; ubyte trail; }   // kind 0: call, 1: rip-relative data
/// A jump to resolve: `at` is the position of its 32 bit displacement
struct Fix { uint at; uint tgt; ubyte kind; }
enum : ubyte { FixJmp = 1, FixLocal = 2, FixJpSkip = 4, FixShort = 8 }    // jmp not jcc; tgt is a code position, not a block; follows a `jp` over it
struct Move { uint d; uint s; }     // d: destination register or 0x100 + slot; s: source value, or 0x8000_0000 + physical register
/// A range of code and where the unwinder continues when a call in it throws
struct EhSite { uint start, end; uint lpad; uint blk, handler; long bcatch; }
struct Cfa { uint at; ubyte reg; }  // after the instruction ending at `at`: reg pushed, or (NOREG) the frame allocated

__gshared
{
    Vec!uint order;          // live instructions in emission order
    Vec!uint pos;            // per instruction: index in order
    Vec!uint iend;           // per instruction: last position where its value is needed
    Vec!uint want, takenUntil;
    Vec!uint rend;           // per phi: last real use, before the extension over its loop
    Vec!ubyte regOf;         // per instruction: register (xmm registers as 16 + n), or NOREG
    Vec!int slotOf;          // per instruction: spill slot, else -1
    Vec!uint bStart, bEnd;   // per block: positions
    Vec!uint callsBefore;    // per position: number of call-like instructions at earlier positions
    Vec!uint blockLabel;     // per block: code offset
    Vec!ubyte code;
    Vec!Fix fixups;
    Vec!uint cutSum;         // resolveJumps: bytes cut before each jump
    Vec!Reloc relocs;
    Vec!Move moves;
    Vec!Cfa cfas;
    Vec!EhSite ehSites;      // in the order of the code, outer handlers before inner ones
    uint frameSize, usedCallee, spillBase, nSpill, npush;
}

bool isCallLike(ref Ins i) { return i.op == Op.call || i.op == Op.tlsaddr; }
bool producesValue(ref Ins i)
{
    if (i.fl & Ffused) return false;
    switch (i.op)
    {
        case Op.store: case Op.memcpy: case Op.trap: case Op.nop: case Op.copy: case Op.konst: case Op.frameaddr: case Op.globaddr: return false;
        case Op.call: return i.ty != Ty.none;
        default: return true;
    }
}

/// Decide what is folded into its user, lay the blocks out in reverse postorder and number the instructions
void layout()
{
    const n = ins.n;
    pos.setLen(n); iend.setLen(n); rend.setLen(n); regOf.setLen(n); slotOf.setLen(n);
    bStart.setLen(B.n); bEnd.setLen(B.n);
    order.n = 0;
    void place(uint v)
    {
        auto i = &ins[v];
        if (!(i.fl & Flive) || i.op == Op.copy || isVirtual(i.op)) return;
        // an add that is only used as an address becomes an addressing mode
        if (i.op == Op.add && i.ty == Ty.i64 && addrUses[v] == uses[v] && !isVirtual(ins[i.b].op))
        {
            i.fl |= Ffused;
            return;
        }
        if (i.fl & Ffused) return;
        pos[v] = order.n; iend[v] = order.n; rend[v] = order.n; regOf[v] = NOREG; slotOf[v] = -1;
        order.push(v);
    }
    bool addrOnly(uint v) { auto i = &ins[v]; return i.op == Op.add && i.ty == Ty.i64 && addrUses[v] == uses[v] && !isVirtual(ins[i.b].op); }
    // a shift that only scales the index of fused addresses becomes part of the addressing mode
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if ((i.fl & Flive) && addrOnly(v) && ins[i.b].op == Op.shl) addrUses[i.b]++;
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto j = &ins[v];
            if ((j.fl & Flive) && j.op == Op.shl && addrUses[v] == uses[v] && isConst(j.b) && constVal(j.b) <= 3 && j.ty == Ty.i64) j.fl |= Ffused;
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        if (blk.term == Term.br)
        {   // a compare whose only use is the branch of its block is emitted with the branch
            const c = blk.cond;
            if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && uses[c] == 1 && blockOf[c] == bi && !(ins[c].fl & Fhoisted)) ins[c].fl |= Ffused;
        }
        // a load whose only use is the next instruction becomes that instruction's memory operand
        foreach (v; blk.first .. blk.last)
        {
            auto l = &ins[v];
            if (l.op != Op.load || !(l.fl & Flive) || (l.fl & Fhoisted) || uses[v] != 1 || l.ty == Ty.i8 || l.ty == Ty.i16) continue;
            uint u = v + 1;
            bool skippable(uint x)
            {
                auto j = &ins[x];
                if (!(j.fl & Flive) || isVirtual(j.op) || j.op == Op.copy || j.op == Op.phi) return true;
                if ((j.fl & Ffused) && (j.op == Op.add || j.op == Op.shl)) return true;
                if (addrOnly(x)) return true;
                return false;
            }
            while (u < blk.last && skippable(u)) u++;
            if (u >= blk.last) continue;
            auto j = &ins[u];
            if (j.fl & Fhoisted) continue;
            const isCmp = j.op == Op.cmp;
            if (isCmp && (j.fl & Ffused))
            {   // emitted with the branch: nothing may come in between
                uint x = u + 1;
                while (x < blk.last && skippable(x)) x++;
                if (x < blk.last) continue;
            }
            const commut = j.op == Op.add || j.op == Op.mul || j.op == Op.and || j.op == Op.or || j.op == Op.xor || j.op == Op.fadd || j.op == Op.fmul;
            const okOp = commut || j.op == Op.sub || j.op == Op.fsub || j.op == Op.fdiv || isCmp;
            if (!okOp || j.ty != l.ty || j.a == j.b || addrOnly(u)) continue;
            if (j.a == v && commut && !isConst(j.b)) { j.a = j.b; j.b = v; }
            if (j.b == v || (j.a == v && isCmp)) l.fl |= Ffused;
        }
        bStart[bi] = order.n;
        for (uint p = blk.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) place(p);
        foreach (v; blk.first .. blk.last) if (!(ins[v].fl & Fhoisted) && ins[v].op != Op.phi) place(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) place(h);
        bEnd[bi] = order.n;
        order.push(none);       // the terminator's position
    }
}

void useAt(uint v, uint p, uint useBlk)
{
    auto i = &ins[v];
    if (isVirtual(i.op)) return;
    if (i.fl & Ffused)
    {
        useAt(i.a, p, useBlk);
        if (hasB(i.op)) useAt(i.b, p, useBlk);
        return;
    }
    // a value defined outside a loop and used inside it is needed until the loop ends
    uint e = p;
    const db = B[blockOf[v]].rpo;
    for (uint L = B[useBlk].loop; L != none; L = loopParent[L])
    {
        if (db >= B[L].rpo && db <= loopEnd[L]) break;
        const le = bEnd[rpoList[loopEnd[L]]];
        if (le > e) e = le;
    }
    if (e > iend[v]) iend[v] = e;
    /* What leaves a loop that only its header exits sees the values of the header's phis as
     * they are at the header: such a use does not keep the phi's value of the iteration alive
     */
    if (i.op == Op.phi)
    {
        const h = blockOf[v];
        if (!(loopEnd[h] != none && headerExitOnly[h] && B[useBlk].rpo > loopEnd[h]) && e > rend[v]) rend[v] = e;
    }
}

void liveness()
{
    callsBefore.setLen(order.n + 1);
    uint ncalls = 0;
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        foreach (p; bStart[bi] .. bEnd[bi])
        {
            callsBefore[p] = ncalls;
            const v = order[p];
            auto i = &ins[v];
            switch (i.op)
            {
                case Op.param: case Op.ehreg: case Op.trap: break;
                case Op.tlsaddr: ncalls++; break;
                case Op.phi:
                {
                    uint k = 0;
                    for (uint e = blk.predHead; e != none; e = edges[e].next, k++)
                    {
                        const pr = edges[e].from;
                        if (B[pr].reach) useAt(phiops[i.a + k], bEnd[pr], pr);
                    }
                    break;
                }
                case Op.call:
                    for (uint k = 0; k < i.b; k += 2) useAt(args[i.a + k], p, bi);
                    if (!calls[i.c].sym) useAt(calls[i.c].target, p, bi);
                    ncalls++;
                    break;
                case Op.load: useAt(i.a, p, bi); break;
                default:
                    useAt(i.a, p, bi);
                    if (hasB(i.op)) useAt(i.b, p, bi);
                    break;
            }
        }
        const pe = bEnd[bi];
        callsBefore[pe] = ncalls;
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw) useAt(blk.cond, pe, bi);
        if (blk.term == Term.retv && blk.retHi != none) useAt(blk.retHi, pe, bi);
    }
    callsBefore[order.n] = ncalls;
}

uint bsfU(uint v) { uint n = 0; while (!(v & 1)) { v >>= 1; n++; } return n; }
uint popcntU(uint v) { uint n = 0; for (; v; v &= v - 1) n++; return n; }

/// A merge phi may take over loop phi ph's register if nothing is in that register at the ends of its predecessors
bool phiTakeoverOk(uint v, uint ph, uint p)
{
    for (uint e = B[blockOf[v]].predHead; e != none; e = edges[e].next)
    {
        const pr = edges[e].from;
        if (!B[pr].reach) continue;
        if (bEnd[pr] > p) return false;                 // v heads a loop itself
        if (bEnd[pr] < pos[ph]) return false;
    }
    return true;
}

bool allocGp(uint r) { return r < 16 && ((gpCallerSaved | gpCalleeSaved) >> r) & 1; }

/// Linear scan over the layout order. A value that cannot get a register lives in a frame slot for its whole life.
void regalloc()
{
    uint[32] act = void; uint nact = 0;
    uint gpFree = gpCallerSaved | gpCalleeSaved, xmmFree = xmmAlloc;
    usedCallee = 0; nSpill = 0;
    int newSlot() { return cast(int)(nSpill++); }
    // want[v]: the phi that v (eventually, through two-address destinations) flows into
    want.setLen(ins.n); takenUntil.setLen(ins.n);
    foreach (v; 0 .. ins.n) { want[v] = none; takenUntil[v] = 0; }
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || ins[v].op != Op.phi || isFloat(ins[v].ty)) continue;
        foreach (k; 0 .. ins[v].b) { const o = phiops[ins[v].a + k]; if (!isVirtual(ins[o].op) && (ins[o].fl & Flive) && want[o] == none && o != v) want[o] = v; }
    }
    foreach_reverse (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || want[v] == none) continue;
        auto i = &ins[v];
        if (i.op < Op.add || i.op > Op.zext || (i.fl & Ffused)) continue;
        const commut = i.op == Op.add || i.op == Op.mul || i.op == Op.and || i.op == Op.or || i.op == Op.xor;
        if (!isVirtual(ins[i.a].op) && want[i.a] == none && ins[i.a].op != Op.phi) want[i.a] = want[v];
        else if (commut && !isVirtual(ins[i.b].op) && want[i.b] == none && ins[i.b].op != Op.phi) want[i.b] = want[v];
    }
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none) continue;
        auto i = &ins[v];
        if (!producesValue(*i)) continue;
        // expire
        for (uint k = 0; k < nact; )
        {
            const a = act[k];
            if (iend[a] <= p)
            {
                const r = regOf[a];
                if (r >= 16) xmmFree |= 1u << (r - 16); else gpFree |= 1u << r;
                act[k] = act[--nact];
            }
            else k++;
        }
        const flt = isFloatVal(v);
        if (i.op == Op.phi)
        {   // a phi at a loop header keeps its register until the moves on the back edges
            for (uint e = B[blockOf[v]].predHead; e != none; e = edges[e].next)
            {
                const pr = edges[e].from;
                if (B[pr].reach && bEnd[pr] > iend[v]) iend[v] = bEnd[pr];
            }
        }
        const crossing = iend[v] > p + 1 && callsBefore[iend[v]] - callsBefore[p + 1] > 0;
        if (flt)
        {
            if (crossing || !xmmFree)
            {
                // spill the active float value that ends last if it outlives this one
                uint best = none;
                if (!crossing) foreach (k; 0 .. nact) if (regOf[act[k]] >= 16 && (best == none || iend[act[k]] > iend[act[best]])) best = k;
                if (best != none && iend[act[best]] > iend[v])
                {
                    const w = act[best];
                    regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
                }
                else slotOf[v] = newSlot();
                continue;
            }
            uint hint = NOREG;
            if (i.op == Op.param && i.c >= 16 && i.c < 30 && (xmmFree >> (i.c - 16)) & 1) hint = i.c;
            if (i.op >= Op.fadd && i.op <= Op.fsqrt && i.op != Op.fcmp && !isVirtual(ins[i.a].op) && regOf[i.a] >= 16 && regOf[i.a] != NOREG && (xmmFree >> (regOf[i.a] - 16)) & 1) hint = regOf[i.a];
            const r = hint != NOREG ? hint : cast(ubyte)(16 + bsfU(xmmFree));
            xmmFree &= ~(1u << (r - 16));
            regOf[v] = cast(ubyte)r; act[nact++] = v;
            continue;
        }
        // a value on its way into a loop phi takes over the phi's register once the phi itself is dead:
        // the phi keeps the register reserved up to its back edges
        if (want[v] != none && !(i.fl & Ffused))
        {
            uint ph = want[v];
            // on the way into a merge phi that is itself on the way into a loop phi
            if (pos[ph] > p && want[ph] != none && ins[want[ph]].op == Op.phi) ph = want[ph];
            if (pos[ph] < p && regOf[ph] < 16 && rend[ph] <= p && takenUntil[ph] <= p && iend[v] <= iend[ph] && iend[ph] > p
                && (i.op != Op.phi || phiTakeoverOk(v, ph, p))
                // a value computed in the header itself would overwrite what a use after the loop reads
                && (blockOf[v] != blockOf[ph] || loopEnd[blockOf[ph]] == none || iend[ph] <= bEnd[rpoList[loopEnd[blockOf[ph]]]]))
            {
                regOf[v] = regOf[ph]; ins[ph].fl |= Fnospill; takenUntil[ph] = iend[v];
                if (i.op == Op.phi) rend[v] = iend[v];
                continue;
            }
        }
        uint cand = crossing ? gpFree & gpCalleeSaved : gpFree;
        if (cand)
        {
            uint r = NOREG;
            // prefer the register of an operand that dies here, or the incoming argument register
            if (i.op == Op.phi)
            {
                foreach (k; 0 .. i.b) { const o = phiops[i.a + k]; if (!isVirtual(ins[o].op) && pos[o] < p && regOf[o] < 16 && (cand >> regOf[o]) & 1) { r = regOf[o]; break; } }
            }
            else if (i.op == Op.param) { if (i.c < 16 && (cand >> i.c) & 1) r = i.c; }
            else if (i.op >= Op.add && i.op <= Op.zext)
            {
                const o = i.a;
                if (!isVirtual(ins[o].op) && !(ins[o].fl & Ffused) && regOf[o] < 16 && (cand >> regOf[o]) & 1) r = regOf[o];
            }
            if (r == NOREG) r = (cand & gpCallerSaved) ? bsfU(cand & gpCallerSaved) : bsfU(cand);
            gpFree &= ~(1u << r);
            usedCallee |= (1u << r) & gpCalleeSaved;
            regOf[v] = cast(ubyte)r; act[nact++] = v;
            continue;
        }
        uint best = none;
        foreach (k; 0 .. nact)
        {
            const r = regOf[act[k]];
            if (r >= 16 || (crossing && !((gpCalleeSaved >> r) & 1)) || (ins[act[k]].fl & Fnospill)) continue;
            if (best == none || iend[act[k]] > iend[act[best]]) best = k;
        }
        if (best != none && iend[act[best]] > iend[v])
        {
            const w = act[best];
            regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
        }
        else slotOf[v] = newSlot();
    }
}

// ---------------------------------------------------------------- x86-64 encoder

struct Mem { ubyte base = NOREG, index = NOREG, scale; int disp; void* sym; }

void b8(uint b) { pragma(inline, true); code.push(cast(ubyte)b); }
void b32(uint v) { pragma(inline, true); if (code.n + 4 > code.cap) code.grow(code.n + 4); *cast(uint*)(code.p + code.n) = v; code.n += 4; }
void b64(ulong v) { b32(cast(uint)v); b32(cast(uint)(v >> 32)); }

/// opc: one byte, or 0x0Fxx for two-byte opcodes; pfx: mandatory prefix or 0
void rr(uint pfx, uint opc, bool w, uint reg, uint rm, bool byteReg = false)
{
    if (pfx) b8(pfx);
    const rex = 0x40 | (w ? 8 : 0) | ((reg & 8) ? 4 : 0) | ((rm & 8) ? 1 : 0);
    if (rex != 0x40 || (byteReg && ((reg & 15) >= 4 || (rm & 15) >= 4))) b8(rex);
    if (opc > 0xFF) b8(0x0F);
    b8(opc);
    b8(0xC0 | ((reg & 7) << 3) | (rm & 7));
}
void rm(uint pfx, uint opc, bool w, uint reg, Mem m, bool byteReg = false)
{
    if (pfx) b8(pfx);
    const rex = 0x40 | (w ? 8 : 0) | ((reg & 8) ? 4 : 0) | ((m.index != NOREG && (m.index & 8)) ? 2 : 0) | ((m.base != NOREG && (m.base & 8)) ? 1 : 0);
    if (rex != 0x40 || (byteReg && (reg & 15) >= 4)) b8(rex);
    if (opc > 0xFF) b8(0x0F);
    b8(opc);
    if (m.sym)
    {   // rip-relative
        b8(((reg & 7) << 3) | 5);
        relocs.push(Reloc(code.n, m.sym, m.disp, 1, 0));
        b32(0);
        return;
    }
    const b = m.base & 7;
    const needSib = m.index != NOREG || b == RSP;
    uint mod = m.disp == 0 && b != RBP ? 0 : (m.disp >= -128 && m.disp <= 127) ? 1 : 2;
    b8((mod << 6) | ((reg & 7) << 3) | (needSib ? 4 : b));
    if (needSib) b8((m.scale << 6) | ((m.index == NOREG ? 4 : m.index & 7) << 3) | b);
    if (mod == 1) b8(m.disp); else if (mod == 2) b32(m.disp);
}
/// rm() followed by an immediate of nimm bytes, which a rip-relative fixup has to know of
void rmImm(uint pfx, uint opc, bool w, uint reg, Mem m, uint imm, uint nimm)
{
    const r0 = relocs.n;
    rm(pfx, opc, w, reg, m);
    if (relocs.n != r0) relocs[r0].trail = cast(ubyte)nimm;
    if (nimm == 1) b8(imm); else if (nimm == 2) { b8(imm); b8(imm >> 8); } else b32(imm);
}

void movRR(uint d, uint s, bool w = true) { if (d != s) rr(0, 0x89, w, s, d); }
void movImm(uint d, ulong v)
{
    if (v == 0) { rr(0, 0x31, false, d, d); return; }
    if (v <= 0xFFFF_FFFF) { if (d & 8) b8(0x41); b8(0xB8 | (d & 7)); b32(cast(uint)v); return; }
    if (cast(long)v == cast(int)v) { b8(0x48 | ((d & 8) ? 1 : 0)); b8(0xC7); b8(0xC0 | (d & 7)); b32(cast(uint)v); return; }
    b8(0x48 | ((d & 8) ? 1 : 0)); b8(0xB8 | (d & 7)); b64(v);
}
Mem slotMem(int slot) { return Mem(RSP, NOREG, 0, cast(int)(spillBase + slot * 8)); }
void fmovRR(uint d, uint s) { if (d != s) rr(0, 0x0F28, false, d - 16, s - 16); }
void fload(uint d, Mem m, ubyte ty) { rm(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F10, false, d - 16, m); }
void fstore(Mem m, uint s, ubyte ty) { rm(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F11, false, s - 16, m); }
/// An xmm register from the bits in a general register
/// A general register from the bits in an xmm register
void gpFromF(uint d, uint s) { rr(0x66, 0x0F7E, true, s - 16, d); }
void fFromGp(uint d, uint s, ubyte ty) { rr(0x66, 0x0F6E, ty == Ty.f64, d - 16, s); }

Mem frameMem(uint obj, int off)
{
    if (obj == outObj) return Mem(RSP, NOREG, 0, off);
    auto fo = &frameObjs[obj];
    if (fo.stackParam) return Mem(RSP, NOREG, 0, cast(int)(frameSize + 8 * npush + 8 + fo.offset + off));
    return Mem(RSP, NOREG, 0, fo.offset + off);
}
void* symOf(ref Ins i) { return cast(void*)cast(size_t)(i.b | (cast(ulong)i.c << 32)); }

/// A general register holding v, materialising constants, addresses and spilled values in `scratch`
uint gp(uint v, uint scratch)
{
    auto i = &ins[v];
    switch (i.op)
    {
        case Op.konst: movImm(scratch, constVal(v)); return scratch;
        case Op.frameaddr: rm(0, 0x8D, true, scratch, frameMem(i.c, cast(int)i.a)); return scratch;
        case Op.globaddr: rm(0, 0x8D, true, scratch, Mem(NOREG, NOREG, 0, cast(int)i.a, symOf(*i))); return scratch;
        default: break;
    }
    if (i.fl & Ffused)
    {
        if (i.op == Op.shl)
        {   // a scaled index used on its own
            const a = gp(i.a, scratch);
            if (a != scratch) rr(0, 0x89, true, a, scratch);
            rr(0, 0xC1, true, 4, scratch); b8(cast(uint)constVal(i.b));
            return scratch;
        }
        rm(0, 0x8D, true, scratch, addrMem(v, 0));
        return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    rm(0, 0x8B, true, scratch, slotMem(slotOf[v]));
    return scratch;
}
uint fp(uint v, uint scratch)
{
    auto i = &ins[v];
    if (i.op == Op.konst)
    {
        if (constVal(v) == 0) { rr(0, 0x0F57, false, scratch - 16, scratch - 16); return scratch; }
        movImm(RAX, constVal(v)); fFromGp(scratch, RAX, i.ty); return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    fload(scratch, slotMem(slotOf[v]), i.ty);
    return scratch;
}
/// Register the result of v is computed into; finish() stores it if v lives in the frame
uint dst(uint v) { return regOf[v] != NOREG ? regOf[v] : isFloatVal(v) ? X14 : RAX; }
void finish(uint v, uint r)
{
    if (regOf[v] != NOREG) return;
    if (slotOf[v] < 0) return;
    if (isFloatVal(v)) fstore(slotMem(slotOf[v]), r, ins[v].ty);
    else rm(0, 0x89, true, r, slotMem(slotOf[v]));
}

Mem addrMem(uint base, int off)
{
    auto i = &ins[base];
    if (i.op == Op.frameaddr) return frameMem(i.c, cast(int)i.a + off);
    if (i.op == Op.globaddr) return Mem(NOREG, NOREG, 0, cast(int)i.a + off, symOf(*i));
    if (i.op == Op.add && (i.fl & Ffused))
    {
        Mem m; m.disp = off;
        m.base = cast(ubyte)gp(i.a, RCX);
        auto j = &ins[i.b];
        if (j.op == Op.shl && (j.fl & Ffused)) { m.index = cast(ubyte)gp(j.a, RDX); m.scale = cast(ubyte)constVal(j.b); }
        else m.index = cast(ubyte)gp(i.b, RDX);
        if (m.index == RSP) assert(0);
        return m;
    }
    return Mem(cast(ubyte)gp(base, RCX), NOREG, 0, off);
}

bool memOp(uint v) { return ins[v].op == Op.load && (ins[v].fl & Ffused); }
Mem loadMem(uint v) { return addrMem(ins[v].a, cast(int)ins[v].c); }
bool usesReg(ref Mem m, uint r) { return m.base == r || m.index == r; }

immutable ubyte[10] ccTab = [0x4, 0x5, 0xC, 0xE, 0xF, 0xD, 0x2, 0x6, 0x7, 0x3];

/// A condition on the flags: a condition code, or the two-flag tests of floating equality
struct JC { ubyte kind; ubyte cc; }     // kind 0: cc; 1: equal and ordered; 2: not equal or unordered
JC jcNot(JC j) { return j.kind == 0 ? JC(0, j.cc ^ 1) : JC(cast(ubyte)(3 - j.kind), 0); }

/// Set the flags for compare instruction v; gives the condition under which it is true
JC emitCmp(uint v)
{
    auto i = &ins[v];
    if (i.op == Op.fcmp)
    {
        const c = cast(Cond)(i.c & 15);
        const swap = c == Cond.lt || c == Cond.le;
        const a = fp(swap ? i.b : i.a, X14), b = fp(swap ? i.a : i.b, X15);
        rr(i.ty == Ty.f64 ? 0x66 : 0, 0x0F2E, false, a - 16, b - 16);       // ucomis
        JC j;
        final switch (c)
        {
            case Cond.gt: case Cond.lt: j = JC(0, 0x7); break;      // above
            case Cond.ge: case Cond.le: j = JC(0, 0x3); break;      // above or equal
            case Cond.eq: j = JC(1, 0); break;
            case Cond.ne: j = JC(2, 0); break;
            case Cond.ult: case Cond.ule: case Cond.ugt: case Cond.uge: assert(0);
        }
        return (i.c & condNeg) ? jcNot(j) : j;
    }
    const JC jc = JC(0, ccTab[i.c]);
    const w = i.ty == Ty.i64;
    if (memOp(i.a))
    {   // cmp [mem], imm or reg
        auto m = loadMem(i.a);
        if (isConst(i.b) && sconstVal(i.b) == cast(int)sconstVal(i.b))
        {
            const c = cast(int)sconstVal(i.b);
            if (c >= -128 && c <= 127) rmImm(0, 0x83, w, 7, m, c, 1); else rmImm(0, 0x81, w, 7, m, c, 4);
            return jc;
        }
        rm(0, 0x39, w, gp(i.b, R11), m);
        return jc;
    }
    if (memOp(i.b)) { const a = gp(i.a, RAX); rm(0, 0x3B, w, a, loadMem(i.b)); return jc; }
    const a = gp(i.a, RAX);
    const pfx = i.ty == Ty.i16 ? 0x66 : 0;
    if (isConst(i.b))
    {
        const c = sconstVal(i.b);
        if (c == 0 && i.ty >= Ty.i32) { rr(0, 0x85, w, a, a); return jc; }
        if (i.ty == Ty.i8) { rr(0, 0x80, false, 7, a, true); b8(cast(uint)c); return jc; }
        if (c == cast(int)c)
        {
            if (c >= -128 && c <= 127) { rr(pfx, 0x83, w, 7, a); b8(cast(uint)c); }
            else { rr(pfx, 0x81, w, 7, a); if (pfx) { b8(cast(uint)c); b8(cast(uint)c >> 8); } else b32(cast(uint)c); }
            return jc;
        }
    }
    const b = gp(i.b, R11);
    if (i.ty == Ty.i8) rr(0, 0x38, false, b, a, true); else rr(pfx, 0x39, w, b, a);
    return jc;
}

/// The scratch register of parallelMoves(): rax, but r11 where rax and rdx hold values (at landing pads)
__gshared ubyte mvTmp = RAX;

/// Emit a set of moves that conceptually happen at once
void parallelMoves(uint first)
{
    const n = moves.n - first;
    auto mv = moves.p + first;
    uint srcReg(uint s) { if (s & 0x8000_0000) return s & 0xFF; if (isVirtual(ins[s].op)) return NOREG; return regOf[s]; }
    // 1. destinations in memory
    foreach (k; 0 .. n)
    {
        if (mv[k].d < 0x100) continue;
        const slot = mv[k].d - 0x100; const s = mv[k].s;
        if (!(s & 0x8000_0000) && isFloatVal(s)) fstore(slotMem(slot), fp(s, X15), ins[s].ty);
        else { const r = (s & 0x8000_0000) ? s & 0xFF : gp(s, mvTmp); if (r >= 16) fstore(slotMem(slot), r, Ty.f64); else rm(0, 0x89, true, r, slotMem(slot)); }
        mv[k].d = NOREG;
    }
    // 2. register to register
    for (;;)
    {
        bool any = false, progress = false;
        foreach (k; 0 .. n)
        {
            const d = mv[k].d;
            if (d == NOREG) continue;
            const sr = srcReg(mv[k].s);
            if (sr == NOREG) continue;                  // loaded in step 3
            if (sr == d) { mv[k].d = NOREG; continue; }
            any = true;
            bool blocked = false;
            foreach (j; 0 .. n) if (j != k && mv[j].d != NOREG && srcReg(mv[j].s) == d) { blocked = true; break; }
            if (blocked) continue;
            if (d >= 16) { if (sr >= 16) fmovRR(d, sr); else fFromGp(d, sr, Ty.f64); }
            else if (sr >= 16) gpFromF(d, sr);
            else movRR(d, sr);
            mv[k].d = NOREG; progress = true;
        }
        if (!any) break;
        if (!progress)
        {   // a cycle: free one register through the scratch register
            foreach (k; 0 .. n)
            {
                if (mv[k].d == NOREG || srcReg(mv[k].s) == NOREG) continue;
                const sr = srcReg(mv[k].s);
                const tmp = sr >= 16 ? X15 : mvTmp;
                if (sr >= 16) fmovRR(tmp, sr); else movRR(tmp, sr);
                foreach (j; 0 .. n) if (mv[j].d != NOREG && srcReg(mv[j].s) == sr) mv[j].s = 0x8000_0000 | tmp;
                break;
            }
        }
    }
    // 3. constants, addresses and frame slots into registers
    foreach (k; 0 .. n)
    {
        const d = mv[k].d;
        if (d == NOREG) continue;
        const s = mv[k].s;
        const sflt = !(s & 0x8000_0000) && isFloatVal(s);
        if (d >= 16)
        {
            if (sflt) { const r = fp(s, d); fmovRR(d, r); }
            else fFromGp(d, gp(s, mvTmp), Ty.f64);
        }
        else if (sflt) gpFromF(d, fp(s, X15));
        else { const r = gp(s, d); movRR(d, r); }
    }
    moves.n = first;
}

uint locOf(uint v) { return regOf[v] != NOREG ? regOf[v] : 0x100 + slotOf[v]; }

/// The moves that carry phi operands along the edge from block `from` to block `to`. Returns false if there are none.
bool phiMoves(uint from, uint to)
{
    auto t = &B[to];
    if (t.phiHead == none) return false;
    uint k = 0;
    for (uint e = t.predHead; e != none; e = edges[e].next, k++) if (edges[e].from == from) break;
    const first = moves.n;
    for (uint p = t.phiHead; p != none; p = phiNext[p])
    {
        auto i = &ins[p];
        if (i.op != Op.phi || !(i.fl & Flive)) continue;
        const s = phiops[i.a + k];
        if (!isVirtual(ins[s].op) && locOf(s) == locOf(p)) continue;
        moves.push(Move(locOf(p), s));
    }
    if (moves.n == first) return false;
    parallelMoves(first);
    return true;
}
bool hasPhiMoves(uint from, uint to)
{
    auto t = &B[to];
    if (t.phiHead == none) return false;
    uint k = 0;
    for (uint e = t.predHead; e != none; e = edges[e].next, k++) if (edges[e].from == from) break;
    for (uint p = t.phiHead; p != none; p = phiNext[p])
    {
        auto i = &ins[p];
        if (i.op != Op.phi || !(i.fl & Flive)) continue;
        const s = phiops[i.a + k];
        if (isVirtual(ins[s].op) || locOf(s) != locOf(p)) return true;
    }
    return false;
}

/// The block emits no code but its (fused) compare and branch
bool testOnly(uint b)
{
    foreach (p; bStart[b] .. bEnd[b])
    {
        auto i = &ins[order[p]];
        if (i.op == Op.phi) continue;
        if ((i.fl & Ffused) && (i.op == Op.cmp)) continue;
        return false;
    }
    return true;
}
/// An empty block that only jumps on, with nothing to move on the way, is skipped
bool isTrampoline(uint b) { return bStart[b] == bEnd[b] && B[b].term == Term.jmp && B[b].s0 != b && !hasPhiMoves(b, B[b].s0); }
uint thread(uint b) { uint n = 0; while (isTrampoline(b) && n++ < 64) b = B[b].s0; return b; }
void jmpTo(uint blk) { b8(0xE9); fixups.push(Fix(code.n, thread(blk), FixJmp)); b32(0); }

/// Jump to blk if jc holds. With blk == none the target is the place patchHere() is called at next.
__gshared uint[2] patchAt; __gshared uint npatch;
void jcc(JC jc, uint blk)
{
    void one(uint cc, ubyte kind)
    {
        b8(0x0F); b8(0x80 | cc);
        if (blk == none) patchAt[npatch++] = fixups.push(Fix(code.n, none, kind | FixLocal));
        else fixups.push(Fix(code.n, thread(blk), kind));
        b32(0);
    }
    final switch (jc.kind)
    {
        case 0: one(jc.cc, 0); break;
        case 1: b8(0x7A); b8(6); one(0x4, FixJpSkip); break;    // jp over; je
        case 2: one(0xA, 0); one(0x5, 0); break;                // jp; jne
    }
}
void patchHere()
{
    foreach (k; 0 .. npatch) fixups[patchAt[k]].tgt = code.n;
    npatch = 0;
}

/// Resolve the jumps, in their short forms where the targets are near
void resolveJumps()
{
    const n = fixups.n;
    if (!n) return;
    uint total = 0;
    cutSum.setLen(n + 1);
    foreach (k; 0 .. n)
    {
        auto f = &fixups[k];
        cutSum[k] = total;
        const t = (f.kind & FixLocal) ? f.tgt : blockLabel[f.tgt];
        const long d = cast(long)t - (f.at + 4);
        const len = (f.kind & FixJmp) ? 3 : 4;
        // other jumps getting shorter only brings the target nearer
        if (d >= 0 ? d <= 127 : d + len >= -128) { f.kind |= FixShort; total += len; }
    }
    cutSum[n] = total;
    if (!total)
    {
        foreach (k; 0 .. n)
        {
            const f = fixups[k];
            *cast(int*)(code.p + f.at) = cast(int)(((f.kind & FixLocal) ? f.tgt : blockLabel[f.tgt]) - (f.at + 4));
        }
        return;
    }
    // position x after the bytes cut before it are gone
    uint adj(uint x)
    {
        uint lo = 0, hi = n;        // the number of jumps whose cuts start before x
        while (lo < hi)
        {
            const mid = (lo + hi) / 2;
            const cs = fixups[mid].at + ((fixups[mid].kind & FixJmp) ? 1 : 0);
            if (cs < x) lo = mid + 1; else hi = mid;
        }
        return x - cutSum[lo];
    }
    foreach (k; 0 .. n)
    {
        const f = fixups[k];
        const t = adj((f.kind & FixLocal) ? f.tgt : blockLabel[f.tgt]);
        const at = adj(f.at);
        if (!(f.kind & FixShort)) *cast(int*)(code.p + f.at) = cast(int)(t - (at + 4));
        else if (f.kind & FixJmp) { code[f.at - 1] = 0xEB; code[f.at] = cast(ubyte)(t - (at + 1)); }
        else
        {
            code[f.at - 2] = 0x70 | (code[f.at - 1] & 0xF);
            code[f.at - 1] = cast(ubyte)(t - at);
            if (f.kind & FixJpSkip) code[f.at - 3] = 2;
        }
    }
    foreach (ref r; relocs[]) r.at = adj(r.at);
    foreach (ref c; cfas[]) c.at = adj(c.at);
    foreach (ref es; ehSites[]) { es.start = adj(es.start); es.end = adj(es.end); es.lpad = adj(es.lpad); }
    uint dst = 0, src = 0;
    foreach (k; 0 .. n)
    {
        const f = fixups[k];
        if (!(f.kind & FixShort)) continue;
        const cs = f.at + ((f.kind & FixJmp) ? 1 : 0);
        if (dst != src) memmove(code.p + dst, code.p + src, cs - src);
        dst += cs - src;
        src = cs + ((f.kind & FixJmp) ? 3 : 4);
    }
    memmove(code.p + dst, code.p + src, code.n - src);
    code.n -= total;
}

void addSp(uint n, bool sub)
{
    if (!n) return;
    if (n < 128) { b8(0x48); b8(0x83); b8(sub ? 0xEC : 0xC4); b8(n); } else { b8(0x48); b8(0x81); b8(sub ? 0xEC : 0xC4); b32(n); }
}

void epilogue()
{
    addSp(frameSize, false);
    foreach_reverse (r; 0 .. 16) if ((usedCallee >> r) & 1) { if (r & 8) b8(0x41); b8(0x58 | (r & 7)); }
    b8(0xC3);
}

void emitIns(uint v)
{
    auto i = &ins[v];
    const ty = i.ty;
    const w = ty == Ty.i64;
    switch (i.op)
    {
    case Op.param: case Op.phi: return;
    case Op.ehreg:
        if (regOf[v] != NOREG) movRR(regOf[v], cast(ubyte)i.c); else if (slotOf[v] >= 0) rm(0, 0x89, true, cast(ubyte)i.c, slotMem(slotOf[v]));
        return;
    case Op.add: case Op.sub: case Op.and: case Op.or: case Op.xor:
    {
        static immutable ubyte[6] opcRM = [0x01, 0x29, 0, 0x21, 0x09, 0x31];
        static immutable ubyte[6] ext = [0, 5, 0, 4, 1, 6];
        const k = i.op - Op.add;
        const d = dst(v);
        if (isConst(i.b) && sconstVal(i.b) == cast(int)sconstVal(i.b))
        {
            const c = cast(int)sconstVal(i.b);
            const a = gp(i.a, RAX);
            if (i.op == Op.add && d != a) { rm(0, 0x8D, w, d, Mem(cast(ubyte)a, NOREG, 0, c)); finish(v, d); return; }
            movRR(d, a, w);
            if (c >= -128 && c <= 127) { rr(0, 0x83, w, ext[k], d); b8(c); } else { rr(0, 0x81, w, ext[k], d); b32(c); }
            finish(v, d); return;
        }
        if (memOp(i.b))
        {
            static immutable ubyte[6] opcMR = [0x03, 0x2B, 0, 0x23, 0x0B, 0x33];
            const a = gp(i.a, RAX);
            auto m = loadMem(i.b);
            if (d != a && usesReg(m, d)) { movRR(RAX, a, w); rm(0, opcMR[k], w, RAX, m); movRR(d, RAX, w); }
            else { movRR(d, a, w); rm(0, opcMR[k], w, d, m); }
            finish(v, d); return;
        }
        const b = gp(i.b, R11), a = gp(i.a, RAX);
        if (d == b && d != a)
        {
            if (i.op != Op.sub) rr(0, opcRM[k], w, a, d);
            else { movRR(RAX, a, w); rr(0, 0x29, w, b, RAX); movRR(d, RAX, w); }
        }
        else if (i.op == Op.add && d != a && b != RSP) rm(0, 0x8D, w, d, Mem(cast(ubyte)a, cast(ubyte)b, 0, 0));
        else { movRR(d, a, w); rr(0, opcRM[k], w, b, d); }
        finish(v, d); return;
    }
    case Op.mul:
    {
        const d = dst(v);
        if (isConst(i.b) && sconstVal(i.b) == cast(int)sconstVal(i.b)) { rr(0, 0x69, w, d, gp(i.a, RAX)); b32(cast(uint)sconstVal(i.b)); finish(v, d); return; }
        if (memOp(i.b))
        {
            const a = gp(i.a, RAX);
            auto m = loadMem(i.b);
            if (d != a && usesReg(m, d)) { movRR(RAX, a, w); rm(0, 0x0FAF, w, RAX, m); movRR(d, RAX, w); }
            else { movRR(d, a, w); rm(0, 0x0FAF, w, d, m); }
            finish(v, d); return;
        }
        const b = gp(i.b, R11), a = gp(i.a, RAX);
        if (d == b) rr(0, 0x0FAF, w, d, a); else { movRR(d, a, w); rr(0, 0x0FAF, w, d, b); }
        finish(v, d); return;
    }
    case Op.shl: case Op.shr: case Op.sar: case Op.rol: case Op.ror:
    {
        const e = i.op == Op.shl ? 4 : i.op == Op.shr ? 5 : i.op == Op.rol ? 0 : i.op == Op.ror ? 1 : 7;
        const d = dst(v);
        if (isConst(i.b)) { movRR(d, gp(i.a, RAX), w); rr(0, 0xC1, w, e, d); b8(cast(uint)constVal(i.b)); finish(v, d); return; }
        const b = gp(i.b, RCX); movRR(RCX, b);
        const a = gp(i.a, RAX);
        movRR(d, a, w); rr(0, 0xD3, w, e, d);
        finish(v, d); return;
    }
    case Op.neg: case Op.not_:
    {
        const d = dst(v); movRR(d, gp(i.a, RAX), w); rr(0, 0xF7, w, i.op == Op.neg ? 3 : 2, d); finish(v, d); return;
    }
    case Op.bswap:
    {
        const d = dst(v); movRR(d, gp(i.a, RAX), w);
        const rex = 0x40 | (w ? 8 : 0) | ((d & 8) ? 1 : 0);
        if (rex != 0x40) b8(rex);
        b8(0x0F); b8(0xC8 | (d & 7));
        finish(v, d); return;
    }
    case Op.bsf: case Op.bsr:
    {
        const d = dst(v); const a = gp(i.a, RAX);
        rr(0, i.op == Op.bsf ? 0x0FBC : 0x0FBD, w, d, a);
        finish(v, d); return;
    }
    case Op.sext: case Op.zext:
    {
        const d = dst(v); const a = gp(i.a, RAX);
        if (i.c == 32) { if (i.op == Op.sext) rr(0, 0x63, true, d, a); else rr(0, 0x89, false, a, d); }
        else if (i.c == 16) rr(0, i.op == Op.sext ? 0x0FBF : 0x0FB7, w, d, a);
        else rr(0, i.op == Op.sext ? 0x0FBE : 0x0FB6, w, d, a, true);
        finish(v, d); return;
    }
    case Op.cmp: case Op.fcmp:
    {
        const jc = emitCmp(v);
        final switch (jc.kind)
        {
            case 0: b8(0x0F); b8(0x90 | jc.cc); b8(0xC0); break;                                 // setcc al
            case 1: b8(0x0F); b8(0x9B); b8(0xC0); b8(0x0F); b8(0x94); b8(0xC2); b8(0x20); b8(0xD0); break;  // setnp al; sete dl; and al,dl
            case 2: b8(0x0F); b8(0x9A); b8(0xC0); b8(0x0F); b8(0x95); b8(0xC2); b8(0x08); b8(0xD0); break;  // setp al; setne dl; or al,dl
        }
        const d = dst(v); rr(0, 0x0FB6, false, d, RAX, true);
        finish(v, d); return;
    }
    case Op.sdiv: case Op.udiv: case Op.smod: case Op.umod:
    {
        const b = gp(i.b, R11);
        movRR(RAX, gp(i.a, RAX), w);
        const signed = i.op == Op.sdiv || i.op == Op.smod;
        if (signed) { if (w) b8(0x48); b8(0x99); } else rr(0, 0x31, false, RDX, RDX);
        rr(0, 0xF7, w, signed ? 7 : 6, b);
        const d = dst(v);
        movRR(d, i.op == Op.sdiv || i.op == Op.udiv ? RAX : RDX, w);
        finish(v, d); return;
    }
    case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
    {
        static immutable ubyte[4] opc = [0x58, 0x5C, 0x59, 0x5E];
        const d = dst(v);
        const pfx = ty == Ty.f32 ? 0xF3 : 0xF2;
        const o = 0x0F00 | opc[i.op - Op.fadd];
        if (memOp(i.b))
        {
            const a = fp(i.a, X14);
            fmovRR(d, a); rm(pfx, o, false, d - 16, loadMem(i.b));
            finish(v, d); return;
        }
        const a = fp(i.a, X14), b = fp(i.b, X15);
        if (d == b && d != a)
        {
            if (i.op == Op.fadd || i.op == Op.fmul) rr(pfx, o, false, d - 16, a - 16);
            else { fmovRR(X14, a); rr(pfx, o, false, X14 - 16, b - 16); fmovRR(d, X14); }
        }
        else { fmovRR(d, a); rr(pfx, o, false, d - 16, b - 16); }
        finish(v, d); return;
    }
    case Op.fneg: case Op.fabs:
    {
        const d = dst(v); const a = fp(i.a, X14);
        const ulong mask = i.op == Op.fneg ? (ty == Ty.f32 ? 0x8000_0000UL : 0x8000_0000_0000_0000UL)
                                           : (ty == Ty.f32 ? 0x7FFF_FFFFUL : 0x7FFF_FFFF_FFFF_FFFFUL);
        movImm(RAX, mask); fFromGp(X15, RAX, ty);
        fmovRR(d, a);
        rr(0, i.op == Op.fneg ? 0x0F57 : 0x0F54, false, d - 16, X15 - 16);     // xorps / andps
        finish(v, d); return;
    }
    case Op.fsqrt:
    {
        const d = dst(v); const a = fp(i.a, X15);
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F51, false, d - 16, a - 16);
        finish(v, d); return;
    }
    case Op.cvtff:
    {
        const d = dst(v); const a = fp(i.a, X15);
        rr(ins[i.a].ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F5A, false, d - 16, a - 16);
        finish(v, d); return;
    }
    case Op.i2f:
    {
        const d = dst(v); const a = gp(i.a, RAX);
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F2A, i.c == 64, d - 16, a);
        finish(v, d); return;
    }
    case Op.u2f:
    {
        const d = dst(v);
        const pfx = ty == Ty.f32 ? 0xF3 : 0xF2;
        movRR(RAX, gp(i.a, RAX));
        rr(0, 0x85, true, RAX, RAX);                    // test rax, rax
        b8(0x78); const j1 = code.n; b8(0);             // js L1
        rr(pfx, 0x0F2A, true, d - 16, RAX);
        b8(0xEB); const j2 = code.n; b8(0);             // jmp L2
        code[j1] = cast(ubyte)(code.n - (j1 + 1));
        movRR(RDX, RAX);
        rr(0, 0xD1, true, 5, RAX);                      // shr rax, 1
        rr(0, 0x83, false, 4, RDX); b8(1);              // and edx, 1
        rr(0, 0x09, true, RDX, RAX);                    // or rax, rdx
        rr(pfx, 0x0F2A, true, d - 16, RAX);
        rr(pfx, 0x0F58, false, d - 16, d - 16);         // add d, d
        code[j2] = cast(ubyte)(code.n - (j2 + 1));
        finish(v, d); return;
    }
    case Op.f2i:
    {
        const d = dst(v); const a = fp(i.a, X15);
        rr(i.c ? 0xF3 : 0xF2, 0x0F2C, w, d, a - 16);
        finish(v, d); return;
    }
    case Op.f2u:
    {
        const d = dst(v);
        const pfx = i.c ? 0xF3 : 0xF2;
        const sty = i.c ? Ty.f32 : Ty.f64;
        fmovRR(X14, fp(i.a, X14));
        movImm(RAX, i.c ? 0x5F00_0000UL : 0x43E0_0000_0000_0000UL);     // 2^63
        fFromGp(X15, RAX, sty);
        rr(i.c ? 0 : 0x66, 0x0F2E, false, X14 - 16, X15 - 16);          // ucomis x, 2^63
        b8(0x73); const j1 = code.n; b8(0);                             // jae L1
        rr(pfx, 0x0F2C, true, d, X14 - 16);
        b8(0xEB); const j2 = code.n; b8(0);                             // jmp L2
        code[j1] = cast(ubyte)(code.n - (j1 + 1));
        rr(pfx, 0x0F5C, false, X14 - 16, X15 - 16);                     // x -= 2^63
        rr(pfx, 0x0F2C, true, d, X14 - 16);
        rr(0, 0x0FBA, true, 7, d); b8(63);                              // btc d, 63
        code[j2] = cast(ubyte)(code.n - (j2 + 1));
        finish(v, d); return;
    }
    case Op.load:
    {
        const d = dst(v);
        auto m = addrMem(i.a, cast(int)i.c);
        if (isFloat(ty)) fload(d, m, ty);
        else if (ty == Ty.i8) rm(0, 0x0FB6, false, d, m);
        else if (ty == Ty.i16) rm(0, 0x0FB7, false, d, m);
        else rm(0, 0x8B, w, d, m);
        finish(v, d); return;
    }
    case Op.store:
    {
        const val = i.b;
        if (isFloat(ty) && !(isConst(val) && ty == Ty.f32)) { const s = fp(val, X15); fstore(addrMem(i.a, cast(int)i.c), s, ty); return; }
        if (isConst(val) && sconstVal(val) == cast(int)sconstVal(val))
        {
            auto m = addrMem(i.a, cast(int)i.c);
            const c = cast(uint)sconstVal(val);
            if (ty == Ty.i8) rmImm(0, 0xC6, false, 0, m, c, 1);
            else if (ty == Ty.i16) rmImm(0x66, 0xC7, false, 0, m, c, 2);
            else rmImm(0, 0xC7, w, 0, m, c, 4);
            return;
        }
        const s = gp(val, RAX);
        auto m = addrMem(i.a, cast(int)i.c);
        if (ty == Ty.i8) rm(0, 0x88, false, s, m, true);
        else if (ty == Ty.i16) rm(0x66, 0x89, false, s, m);
        else rm(0, 0x89, w, s, m);
        return;
    }
    case Op.call:
    {
        auto ci = &calls[i.c];
        if (!ci.sym) movRR(R11, gp(ci.target, R11));
        const m0 = moves.n;
        for (uint k = 0; k < i.b; k += 2) moves.push(Move(args[i.a + k + 1], args[i.a + k]));
        parallelMoves(m0);
        if (ci.variadic) movImm(RAX, ci.nxmm);
        if (ci.sym) { b8(0xE8); relocs.push(Reloc(code.n, ci.sym, 0, 0, 0)); b32(0); }
        else { b8(0x41); b8(0xFF); b8(0xD3); }          // call r11
        if (ci.reg2 != noReg && ci.reg2 >= 16) fmovRR(X15, ci.reg2);    // keep the second result from the move of the first
        if (ty != Ty.none)
        {
            if (isFloat(ty)) { if (regOf[v] != NOREG) fmovRR(regOf[v], ci.reg1); else if (slotOf[v] >= 0) fstore(slotMem(slotOf[v]), ci.reg1, ty); }
            else if (ci.reg1 >= 16) { if (regOf[v] != NOREG) gpFromF(regOf[v], ci.reg1); else if (slotOf[v] >= 0) fstore(slotMem(slotOf[v]), ci.reg1, Ty.f64); }
            else if (regOf[v] != NOREG) movRR(regOf[v], ci.reg1); else if (slotOf[v] >= 0) rm(0, 0x89, true, ci.reg1, slotMem(slotOf[v]));
        }
        return;
    }
    case Op.callhi:
    {
        const src = i.c >= 16 ? X15 : i.c;
        if (isFloat(ty)) { if (regOf[v] != NOREG) fmovRR(regOf[v], src); else if (slotOf[v] >= 0) fstore(slotMem(slotOf[v]), src, ty); }
        else if (src >= 16) { if (regOf[v] != NOREG) gpFromF(regOf[v], src); else if (slotOf[v] >= 0) fstore(slotMem(slotOf[v]), src, Ty.f64); }
        else if (regOf[v] != NOREG) movRR(regOf[v], src); else if (slotOf[v] >= 0) rm(0, 0x89, true, src, slotMem(slotOf[v]));
        return;
    }
    case Op.tlsaddr:
    {
        // data16 lea rdi, sym@tlsgd[rip]; data16 data16 rex.W call __tls_get_addr@plt
        b8(0x66); b8(0x48); b8(0x8D); b8(0x3D); relocs.push(Reloc(code.n, symOf(*i), 0, 1, 0)); b32(0);
        b8(0x66); b8(0x66); b8(0x48); b8(0xE8); relocs.push(Reloc(code.n, cast(void*)tls_get_addr_sym, 0, 0, 0)); b32(0);
        if (regOf[v] != NOREG) movRR(regOf[v], RAX); else if (slotOf[v] >= 0) rm(0, 0x89, true, RAX, slotMem(slotOf[v]));
        return;
    }
    case Op.memcpy:
    {
        const s = gp(i.b, RCX), d = gp(i.a, RDX);
        uint o = 0;
        for (; o + 8 <= i.c; o += 8) { rm(0, 0x8B, true, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x89, true, RAX, Mem(cast(ubyte)d, NOREG, 0, o)); }
        for (; o + 4 <= i.c; o += 4) { rm(0, 0x8B, false, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x89, false, RAX, Mem(cast(ubyte)d, NOREG, 0, o)); }
        for (; o < i.c; o++) { rm(0, 0x0FB6, false, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x88, false, RAX, Mem(cast(ubyte)d, NOREG, 0, o), true); }
        return;
    }
    case Op.trap: b8(0x0F); b8(0x0B); return;
    default: assert(0);
    }
}

/// Emit the machine code of the current function into `code`
void emit()
{
    // frame: outgoing stack arguments, locals that live in memory, spill slots
    uint off = (maxOutArgs + 7) & ~7;
    bool align16 = false;
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if (i.op == Op.frameaddr && (i.fl & Flive) && i.c != outObj) frameObjs[i.c].offset = frameObjs[i.c].stackParam ? frameObjs[i.c].offset : -2;
    }
    // variables that nested functions refer to are in memory whether this function uses them or not
    foreach (s; 0 .. nsym)
        if (frameObjs[s].local && !frameObjs[s].stackParam && frameObjs[s].state == 0 && (globsym[s].ty() & mTYvolatile))
            frameObjs[s].offset = -2;
    foreach (s; 0 .. frameObjs.n)
    {
        auto fo = &frameObjs[s];
        if (fo.stackParam || fo.offset != -2) continue;
        const al = fo.alignment >= 16 ? 16 : 8;
        if (al == 16) align16 = true;
        off = (off + al - 1) & ~(al - 1);
        fo.offset = off;
        off += (fo.size + 7) & ~7;
        if (!fo.size) off += 8;
    }
    spillBase = off;
    off += nSpill * 8;
    npush = popcntU(usedCallee);
    if (hasCalls || align16)
    {
        off = (off + 15) & ~15;
        if (((8 + 8 * npush + off) & 15) != 0) off += 8;
    }
    else
        off = (off + 7) & ~7;       // a leaf: the stack pointer need not be aligned
    frameSize = off;
    // nested functions find the variables by the differences of their offsets
    const long anchor = frameAnchor != none && frameObjs[frameAnchor].offset >= 0 ? frameObjs[frameAnchor].offset : 0;
    foreach (s; 0 .. nsym)
    {
        auto fo = &frameObjs[s];
        if (!fo.local || fo.offset < 0) continue;
        globsym[s].Soffset = (fo.stackParam ? frameSize + 8 * npush + 8 + fo.offset : fo.offset) - anchor;
    }
    code.n = 0; relocs.n = 0; fixups.n = 0; moves.n = 0; cfas.n = 0; npatch = 0; ehSites.n = 0;
    if (code.cap < 4096) code.grow(4096);
    foreach (r; 0 .. 16) if ((usedCallee >> r) & 1) { if (r & 8) b8(0x41); b8(0x50 | (r & 7)); cfas.push(Cfa(code.n, cast(ubyte)r)); }
    if (frameSize) { addSp(frameSize, true); cfas.push(Cfa(code.n, NOREG)); }
    // incoming parameters
    {
        const m0 = moves.n;
        auto eb = &B[entry];
        foreach (v; eb.first .. eb.last)
        {
            auto i = &ins[v];
            if (i.op != Op.param) continue;
            if (!(i.fl & Flive) || (regOf[v] == NOREG && slotOf[v] < 0)) continue;
            moves.push(Move(locOf(v), 0x8000_0000 | i.c));
        }
        parallelMoves(m0);
    }
    blockLabel.setLen(B.n);
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        blockLabel[bi] = code.n;
        if (bi != entry && isTrampoline(bi)) continue;
        foreach (p; bStart[bi] .. bEnd[bi])
        {
            if (code.n + 512 > code.cap) code.grow(code.n + 512);
            emitIns(order[p]);
        }
        uint next = none;
        foreach (rj; ri + 1 .. rpoList.n) if (!isTrampoline(rpoList[rj])) { next = rpoList[rj]; break; }
        final switch (blk.term)
        {
            case Term.none: case Term.exit: b8(0x0F); b8(0x0B); break;      // ud2
            case Term.ret: epilogue(); break;
            case Term.retv:
            {
                const m0 = moves.n;
                moves.push(Move(retReg1, blk.cond));
                if (blk.retHi != none && retReg2 != noReg) moves.push(Move(retReg2, blk.retHi));
                parallelMoves(m0);
                epilogue();
                break;
            }
            case Term.inv:
            {
                const s0 = swsucc[blk.s0];
                for (uint k = blk.s1 - 1; k >= 1; k--)
                    ehSites.push(EhSite(blockLabel[bi], code.n, 0, bi, swsucc[blk.s0 + k], swval[blk.s0 + k]));
                phiMoves(bi, s0);
                if (thread(s0) != next) jmpTo(s0);
                break;
            }
            case Term.jmp:
            {
                phiMoves(bi, blk.s0);
                const h = thread(blk.s0);
                if (h == next) break;
                // loop rotation: a jump to a block that only tests and branches gets a copy of the test
                auto hb = &B[h];
                if (hb.term == Term.br && (ins[hb.cond].fl & Ffused) && ins[hb.cond].op == Op.cmp && testOnly(h)
                    && !hasPhiMoves(h, hb.s0) && !hasPhiMoves(h, hb.s1))
                {
                    const jc = emitCmp(hb.cond);
                    if (thread(hb.s1) == next) jcc(jc, hb.s0);
                    else if (thread(hb.s0) == next) jcc(jcNot(jc), hb.s1);
                    else { jcc(jc, hb.s0); jmpTo(hb.s1); }
                    break;
                }
                jmpTo(blk.s0);
                break;
            }
            case Term.br:
            {
                const c = blk.cond;
                JC jc;
                if (ins[c].fl & Ffused) jc = emitCmp(c);
                else { const r = gp(c, RAX); rr(0, 0x85, false, r, r); jc = JC(0, 0x5); }
                const tMoves = hasPhiMoves(bi, blk.s0);
                if (!tMoves)
                {
                    if (thread(blk.s0) == next && !hasPhiMoves(bi, blk.s1)) { jcc(jcNot(jc), blk.s1); break; }
                    jcc(jc, blk.s0);
                    phiMoves(bi, blk.s1);
                    if (thread(blk.s1) != next) jmpTo(blk.s1);
                }
                else
                {   // moves for the taken edge go in a stub after the fall-through path
                    jcc(jc, none);
                    const save = patchAt; const nsave = npatch; npatch = 0;
                    phiMoves(bi, blk.s1);
                    jmpTo(blk.s1);
                    patchAt = save; npatch = nsave;
                    patchHere();
                    phiMoves(bi, blk.s0);
                    if (thread(blk.s0) != next) jmpTo(blk.s0);
                }
                break;
            }
            case Term.sw:
            {
                // compare chain; edges with phi moves go through stubs
                const r = gp(blk.cond, RAX);
                movRR(RAX, r);
                const ncase = blk.s1 - 1;
                if (code.n + ncase * 32 + 4096 > code.cap) code.grow(code.n + ncase * 32 + 4096);
                foreach (k; 0 .. ncase)
                {
                    const cv = swval[blk.s0 + 1 + k];
                    if (cv == cast(int)cv) { b8(0x48); b8(0x3D); b32(cast(uint)cv); } else { movImm(R11, cv); rr(0, 0x39, true, R11, RAX); }
                    const t = swsucc[blk.s0 + 1 + k];
                    if (hasPhiMoves(bi, t))
                    {   // jne over the moves and the jump
                        b8(0x0F); b8(0x85); const fx = fixups.push(Fix(code.n, none, FixLocal)); b32(0);
                        phiMoves(bi, t);
                        jmpTo(t);
                        fixups[fx].tgt = code.n;
                        // the moves may have used rax
                        movRR(RAX, gp(blk.cond, RAX));
                    }
                    else { b8(0x0F); b8(0x84); fixups.push(Fix(code.n, thread(t), 0)); b32(0); }
                }
                const dflt = swsucc[blk.s0];
                phiMoves(bi, dflt);
                if (thread(dflt) != next) jmpTo(dflt);
                break;
            }
        }
    }
    // the moves on the way from a throwing call to a handler: the unwinder leaves rax and rdx set
    foreach (ref es; ehSites[])
    {
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        if (!hasPhiMoves(es.blk, es.handler)) { es.lpad = blockLabel[thread(es.handler)]; continue; }
        es.lpad = code.n;
        mvTmp = R11;
        phiMoves(es.blk, es.handler);
        mvTmp = RAX;
        jmpTo(es.handler);
    }
    resolveJumps();
}

/// Allocate registers and generate the code of the function in SSA form into this module's buffer
public void x64Generate(Symbol* sfunc)
{
    layout();
    liveness();
    regalloc();
    emit();
}

/// Write the code generated by x64Generate() as the code of sfunc, at the current offset of its segment
public void kernWrite(Symbol* sfunc)
{
    const seg = sfunc.Sseg;
    const targ_size_t base = Offset(seg);
    uint p = 0;
    foreach (ref r; relocs[])
    {
        if (r.at > p) objmod.bytes(seg, base + p, code.p[p .. r.at]);
        Symbol* s = cast(Symbol*)r.sym;
        if (r.kind == 0)
        {
            if (s.Sseg == seg && (s.Sclass == SC.static_ || s.Sclass == SC.global) && s.Sxtrnnum == 0)
            {
                int ad = cast(int)(s.Soffset - (base + r.at) - 4);
                objmod.bytes(seg, base + r.at, (cast(void*)&ad)[0 .. 4]);
            }
            else
                objmod.reftoident(seg, base + r.at, s, 0, CF.selfrel | CF.off);
        }
        else
            objmod.reftoident(seg, base + r.at, s, cast(targ_size_t)cast(long)(r.addend - 4 - r.trail), CF.off | CF.pc32);
        p = r.at + 4;
    }
    if (code.n > p) objmod.bytes(seg, base + p, code.p[p .. code.n]);
    Offset(seg) = base + code.n;
    sfunc.Ssize = code.n;

    // unwinding: the registers pushed and the frame
    uint cfa = 8;
    foreach (ref c; cfas[])
    {
        dwarf_CFA_set_loc(c.at);
        if (c.reg == NOREG) cfa += frameSize;
        else cfa += 8;
        dwarf_CFA_set_reg_offset(RSP, cfa);
        if (c.reg != NOREG) dwarf_CFA_offset(c.reg, -cast(int)cfa);
    }
    cgstate.usednteh = 0;
    if (ehSites.n)
    {
        import dmd.backend.dwarfeh : dwehtable, DwEhTableEntry, actionTableInsert, writeDwarfEh;
        import dmd.backend.dwarfdbginf : dwarf_except_table_alloc;
        import dmd.common.outbuffer : OutBuffer;
        cgstate.usednteh = EHtry;
        const eseg = dwarf_except_table_alloc(sfunc);
        OutBuffer* buf = SegData[eseg].SDbuf;
        buf.reserve(100);
        sfunc.Sfunc.LSDAoffset = cast(uint)buf.length();
        dwehtable.reset();
        OutBuffer atbuf;
        {
            DwEhTableEntry* d = dwehtable.push();
            *d = DwEhTableEntry.init;
            d.start = 0; d.end = code.n; d.prev = -1;
        }
        foreach (ref es; ehSites[])
        {
            if (es.start >= es.end) continue;
            DwEhTableEntry* d = dwehtable.push();
            *d = DwEhTableEntry.init;
            d.start = es.start; d.end = es.end; d.lpad = es.lpad; d.prev = -1;
            if (es.bcatch)
            {
                block* bf = cast(block*)cast(size_t)es.bcatch;
                d.bcatch = bf;
                uint[] pat = (*bf.actionTable)[];
                uint offset = -1;
                for (size_t u = pat.length; u; --u)
                    offset = actionTableInsert(&atbuf, pat[u - 1], offset);
                d.action = offset + 1;
            }
        }
        writeDwarfEh(sfunc, eseg, buf, 0, dwehtable, atbuf);
    }
    sfunc.Sfunc.Fflags &= ~Fnothrow;
    if (!hasCalls) sfunc.Sfunc.Fflags |= Fnothrow;
}
