/**
 * Fast backend kernel: layout of the blocks, live intervals and linear-scan
 * register allocation, shared by the targets.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/alloc.d, backend/kern/alloc.d)
 */

module dmd.backend.kern.alloc;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.code;
import dmd.backend.global;
import dmd.backend.symbol;
import dmd.backend.x86.cgcod : cgstate;

import core.stdc.string : memset;
import dmd.backend.kern.ssa;
import dmd.backend.kern.lower;

nothrow:

private enum ubyte NOREG = 0xFF;

struct Move { uint d; uint s; }     // d: destination register or 0x100 + slot; s: source value, or 0x8000_0000 + physical register
/// A range of code and where the unwinder continues when a call in it throws
struct EhSite { uint start, end; uint lpad; uint blk, handler; long bcatch; }
__gshared
{
    Vec!uint order;          // live instructions in emission order
    Vec!uint pos;            // per instruction: index in order
    Vec!uint iend;           // per instruction: last position where its value is needed
    Vec!ubyte hint;
    Vec!uint want;
    // the phis that other values want the register of (the first 64 of them): where they are live
    Vec!ubyte candIdx;       // per instruction: its number among them, or 0xFF
    uint ncand;
    Vec!ulong candGen, candOut, candDef, candIn;    // per block: used before defined, used at its end or after it, defined, live at its start
    uint[64] candUseHead;    // per candidate: its uses, by position
    Vec!uint candUseNext, candUsePos;
    Vec!uint rend;           // per phi: last real use, before the extension over its loop
    Vec!ubyte regOf;         // per instruction: register (floating point registers as fpBase + n), or NOREG
    Vec!int slotOf;          // per instruction: spill slot, else -1
    Vec!uint bStart, bEnd;   // per block: positions
    Vec!uint callsBefore;    // per position: number of call-like instructions at earlier positions
    Vec!uint spillW;         // per instruction: its uses, weighted by loop depth (what spilling it costs)
    Vec!ubyte blkDepth;      // per block: loop depth
    Vec!ubyte coldCross;     // per instruction: needed after a call of a block that does not continue
    uint coldCallAt = none;  // liveness: position of the last call so far in such a block, or none
    Vec!uint blockLabel;     // per block: code offset
    Vec!ubyte code;
    Vec!Move moves;
    Vec!EhSite ehSites;      // in the order of the code, outer handlers before inner ones
    uint frameSize, usedCallee, usedCalleeF, spillBase, nSpill, npush;
    // the target's registers: general registers are numbered below fpBase, floating point registers from it
    uint gpCallerSaved, gpCalleeSaved, fpCallerSaved, fpCalleeSaved;
    /* caller-saved registers that a value needed across calls may have all the same, with a home
     * slot it is stored to where it is made and loaded from after each call (no call result is in them)
     */
    uint gpReloadOk, fpReloadOk;
    Vec!int homeOf;          // per instruction: the home slot of a value in such a register, else -1
    Vec!uint reloadVals;     // the values that have one
    Vec!uint callsW;         // per position: calls at earlier positions, weighted by loop depth
    bool fuseBits;           // ... and by a branch on one bit of it (AArch64 tbz)
    bool fuseTests;          // (x & constant) is tested by the compare with zero using it
    bool fuseMulAdd;         // a product used only by an add or subtract becomes a multiply-add (AArch64 madd/msub)
    bool fuseExtIndex;       // an index sign or zero extended from 32 bits only for addresses is extended by the addressing mode (AArch64)
    bool constsWhole;        // one instruction makes any constant or address (x86-64)
    bool fuseScaled;         // an add can scale its second operand (x86-64 lea)
    bool fuseLoads;          // a load can be the memory operand of the instruction using it
    bool fuseStores;         // ... and what is made of it, stored to where it is from, is made in memory
    bool fuseIndexOffs = true;   // an address can be a base, an index and an offset at once
}

struct LineRec { uint at, line; }
__gshared Vec!LineRec lineRecs;     // code offsets where the code of a source position starts
__gshared uint lastLine, endLine;
__gshared long frameAnchorOff;      // offset from the stack pointer of what Soffset of the variables is relative to

/// The code of instruction v starts at code offset `at`
void noteLine(uint v, uint at)
{
    static if (kernForceInline) pragma(inline, true);
    if (!dbgLines) return;
    const l = lineOf[v];
    if (l && l != lastLine)
    {
        lastLine = l;
        if (lineRecs.n && lineRecs[lineRecs.n - 1].at == at) lineRecs[lineRecs.n - 1].line = l;
        else lineRecs.push(LineRec(at, l));
    }
}

/// The code returning from the function starts at code offset `at`: the line the function ends at
void noteEndLine(uint at)
{
    if (!dbgLines) return;
    auto f = funcsym_p.Sfunc;
    if (!f.Fendline.Slinnum) return;
    if (!endLine) endLine = linePos.push(f.Fendline) + 1;
    if (endLine == lastLine) return;
    lastLine = endLine;
    if (lineRecs.n && lineRecs[lineRecs.n - 1].at == at) lineRecs[lineRecs.n - 1].line = endLine;
    else lineRecs.push(LineRec(at, endLine));
}

/// Tell the debug info where the variables are: in the frame at Soffset, or nowhere
void debugLocs()
{
    if (!dbgLines) return;
    foreach (s; 0 .. nsym)
    {
        auto fo = &frameObjs[s];
        globsym[s].SdbgLoc = fo.local && fo.offset >= 0 ? DbgLoc.slot : DbgLoc.none;
    }
}

/// Line numbers and frame base of the function written at offset `base` of its segment
void writeDebug(Symbol* sfunc, targ_size_t base, uint dwarfSp)
{
    import dmd.backend.dwarfdbginf : dwarfKernFrame, dwarfKernReg, dwarfKernOff;
    import dmd.backend.obj : objmod;
    cgstate.funcoffset = base;
    dwarfKernFrame = dbgLines;
    if (!dbgLines) return;
    dwarfKernReg = dwarfSp;
    dwarfKernOff = cast(int)frameAnchorOff;
    const seg = sfunc.Sseg;
    if (!lineRecs.n || lineRecs[0].at != 0)
        objmod.linnum(sfunc.Sfunc.Fstartline, seg, base);
    foreach (ref l; lineRecs[])
        objmod.linnum(linePos[l.line - 1], seg, base + l.at);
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

/// (x >> k) & 2^b tested for a branch: the shift goes into the bit number (AArch64 tbz)
void fuseBitShift(uint and_, uint bi)
{
    auto a = &ins[and_];
    const sh = a.a;
    auto s = &ins[sh];
    if ((s.op != Op.shr && s.op != Op.sar) || s.ty != a.ty || !isConst(s.b) || uses[sh] != 1 || blockOf[sh] != bi ||
        (s.fl & (Fhoisted | Ffused)) || isVirtual(ins[s.a].op)) return;
    const width = a.ty == Ty.i64 ? 64 : 32;
    const ulong m = a.ty == Ty.i64 ? constVal(a.b) : cast(uint)constVal(a.b);
    uint bit = 0;
    while (!((m >> bit) & 1)) bit++;
    if (bit + constVal(s.b) < width) s.fl |= Ffused;
}

private __gshared Vec!uint extUses;     // per instruction: uses as an extended index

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
        if (i.op == Op.add && i.ty == Ty.i64 && addrUses[v] == uses[v] && !isVirtual(ins[i.b].op) && (fuseIndexOffs || !(i.fl & Foffs)))
        {
            i.fl |= Ffused;
            return;
        }
        if (i.fl & Ffused) return;
        pos[v] = order.n; iend[v] = order.n; rend[v] = order.n; regOf[v] = NOREG; slotOf[v] = -1;
        order.push(v);
    }
    bool addrOnly(uint v) { auto i = &ins[v]; return i.op == Op.add && i.ty == Ty.i64 && addrUses[v] == uses[v] && !isVirtual(ins[i.b].op) && (fuseIndexOffs || !(i.fl & Foffs)); }
    // the sum of a base and an index that is used with an offset is made once, in a register
    static bool scales(uint v) { return ins[v].op == Op.shl && isConst(ins[v].b) && constVal(ins[v].b) <= 3; }
    bool anyShl = false;
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if (!(i.fl & Flive)) continue;
            if (i.op == Op.shl) anyShl = true;
            else if (i.op == Op.add && i.ty == Ty.i64 && scales(i.a) && !scales(i.b)) { const t = i.a; i.a = i.b; i.b = t; }     // (the index is the second operand)
            else if (!fuseIndexOffs && (i.op == Op.load || i.op == Op.store) && i.c != 0 && uses[i.a] > 1) ins[i.a].fl |= Foffs;
        }
    }
    // a shift that only scales the index of fused addresses becomes part of the addressing mode
    if (anyShl) foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if ((i.fl & Flive) && i.op == Op.add && ins[i.b].op == Op.shl && (addrOnly(v) || (fuseScaled && i.a != i.b && (i.ty == Ty.i64 || i.ty == Ty.i32) && ins[i.b].ty == i.ty && !isVirtual(ins[i.a].op)))) addrUses[i.b]++;
        }
    }
    if (anyShl) foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto j = &ins[v];
            if ((j.fl & Flive) && j.op == Op.shl && addrUses[v] == uses[v] && isConst(j.b) && !isConst(resolve(j.a)) && constVal(j.b) <= 3 && (j.ty == Ty.i64 || (fuseScaled && j.ty == Ty.i32))) j.fl |= Ffused;
        }
    }
    if (fuseExtIndex)
    {
        extUses.setLen(ins.n);
        foreach (ref e; extUses[]) e = 0;
    }
    if (fuseExtIndex)
    {   // count the address uses of 32 to 64 bit extensions: as the index of a fused add, directly or scaled
        foreach (ri; 0 .. rpoList.n)
        {
            auto blk = &B[rpoList[ri]];
            foreach (v; blk.first .. blk.last)
            {
                auto i = &ins[v];
                if (!(i.fl & Flive)) continue;
                // (each user once: a scaling shift is one use of the extension however many addresses share it)
                uint x = none;
                if (i.op == Op.shl && (i.fl & Ffused)) x = i.a;
                else if (addrOnly(v) && ins[i.b].op != Op.shl) x = i.b;
                if (x != none && (ins[x].op == Op.sext || ins[x].op == Op.zext) && ins[x].c == 32) extUses[x]++;
            }
        }
        foreach (ri; 0 .. rpoList.n)
        {
            auto blk = &B[rpoList[ri]];
            foreach (v; blk.first .. blk.last)
            {
                auto j = &ins[v];
                if ((j.fl & Flive) && (j.op == Op.sext || j.op == Op.zext) && j.c == 32 && j.ty == Ty.i64 && extUses[v] == uses[v] && uses[v] &&
                    !(j.fl & (Ffused | Fhoisted)) && !isVirtual(ins[j.a].op))
                    j.fl |= Ffused;
                extUses[v] = 0;
            }
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        if (blk.term == Term.br)
        {   // a compare whose only use is the branch of its block is emitted with the branch
            const c = blk.cond;
            if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && uses[c] == 1 && blockOf[c] == bi) ins[c].fl |= Ffused;
            // a branch on one bit (x & 2^k) tests the bit
            auto a = &ins[c];
            if (fuseBits && a.op == Op.and && uses[c] == 1 && blockOf[c] == bi && (a.ty == Ty.i32 || a.ty == Ty.i64) && isConst(a.b) &&
                !(a.fl & (Fhoisted | Ffused)) && !isVirtual(ins[a.a].op))
            {
                const ulong m = a.ty == Ty.i64 ? constVal(a.b) : cast(uint)constVal(a.b);
                if (m && !(m & (m - 1))) { a.fl |= Ffused; fuseBitShift(c, bi); }
            }
        }
        // (x & constant) compared with zero: the compare tests the bits
        if (fuseTests) foreach (v; blk.first .. blk.last)
        {
            auto c = &ins[v];
            if (c.op != Op.cmp || !(c.fl & Flive) || (c.fl & Fhoisted) || (c.c != Cond.eq && c.c != Cond.ne) || (c.ty != Ty.i32 && c.ty != Ty.i64)) continue;
            if (!isConst(c.b) || constVal(c.b) != 0) continue;
            auto a = &ins[c.a];
            if (a.op == Op.and && uses[c.a] == 1 && a.ty == c.ty && (isConst(a.b) || !fuseBits) && !isVirtual(ins[a.a].op) && !(a.fl & (Fhoisted | Ffused)) && blockOf[c.a] == bi)
            {
                a.fl |= Ffused;
                if (!fuseBits) continue;
                const ulong m = a.ty == Ty.i64 ? constVal(a.b) : cast(uint)constVal(a.b);
                if (m && !(m & (m - 1))) fuseBitShift(c.a, bi);
            }
        }
        /* a compare whose only use is a select is emitted with it; one with a few such uses is
         * emitted again for each: that is less than making it a value and testing that
         */
        {
            blkSels.n = 0;
            foreach (v; blk.first .. blk.last)
                if (ins[v].op == Op.sel && (ins[v].fl & Flive) && !(ins[v].fl & Fhoisted) && blockOf[v] == bi) blkSels.push(v);
            for (uint h = blk.hoistHead; h != none; h = hoistNext[h])
                if (ins[h].op == Op.sel && (ins[h].fl & Flive)) blkSels.push(h);
            if (blkSels.n > 1) foreach (v; blkSels[])
            {
                const c = resolve(ins[v].c);
                if (ins[c].op != Op.cmp || uses[c] < 2 || uses[c] > 3 || (ins[c].fl & Ffused) || isVec(ins[v].ty)) continue;
                uint ns = 0;
                foreach (k; blkSels[]) if (resolve(ins[k].c) == c && ins[k].a != c && ins[k].b != c) ns++;
                if (ns == uses[c]) ins[c].fl |= Ffused;
            }
        }
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h])
        {
            if (ins[h].op != Op.sel || !(ins[h].fl & Flive)) continue;
            const c = ins[h].c;
            if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && uses[c] == 1) ins[c].fl |= Ffused;
        }
        foreach (v; blk.first .. blk.last)
        {
            if (ins[v].op != Op.sel || !(ins[v].fl & Flive) || (ins[v].fl & Fhoisted) || blockOf[v] != bi) continue;
            const c = resolve(ins[v].c);
            if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && uses[c] == 1 && blockOf[c] == bi && !(ins[c].fl & Fhoisted)) ins[c].fl |= Ffused;
        }
        // a load, an operation and a store to the same address: in memory
        if (fuseStores && blk.memEpoch) foreach (s; blk.first .. blk.last)
        {
            auto st = &ins[s];
            if (st.op != Op.store || !(st.fl & Flive) || (st.fl & Fvolatile) || isFloat(st.ty) || isVec(st.ty) || blockOf[s] != bi) continue;
            const w = st.b;
            auto o = &ins[w];
            if (o.op != Op.add && o.op != Op.sub && o.op != Op.and && o.op != Op.or && o.op != Op.xor) continue;
            if (o.ty < st.ty || uses[w] != 1 || w < blk.first || w >= s || (o.fl & (Fhoisted | Ffused)) || blockOf[w] != bi || o.a == o.b) continue;
            bool from(uint l)
            {
                auto i = &ins[l];
                return i.op == Op.load && i.a == st.a && i.c == st.c && i.ty == st.ty && uses[l] == 1 && l >= blk.first && l < w &&
                    !(i.fl & (Fhoisted | Ffused | Fvolatile)) && blockOf[l] == bi;
            }
            if (o.op != Op.sub && !from(o.a) && from(o.b)) { const t = o.a; o.a = o.b; o.b = t; }
            if (!from(o.a) || (isVirtual(ins[o.b].op) && !isConst(o.b)) || (ins[o.b].fl & Ffused)) continue;
            bool clear = true;
            foreach (v; o.a + 1 .. s)
                if ((ins[v].fl & Flive) && blockOf[v] == bi && (ins[v].op == Op.store || ins[v].op == Op.memcpy || isCallLike(ins[v]))) { clear = false; break; }
            if (!clear) continue;
            ins[o.a].fl |= Ffused;
            o.fl |= Ffused;
        }
        // a load whose only use is the next instruction becomes that instruction's memory operand
        foreach (v; blk.first .. blk.last)
        {
            auto l = &ins[v];
            if (!fuseLoads) break;
            if (l.op != Op.load || !(l.fl & Flive) || (l.fl & (Fhoisted | Ffused)) || uses[v] != 1 || l.ty == Ty.i8 || l.ty == Ty.i16 || isVec(l.ty)) continue;   // (v4: SSE memory operands have to be aligned)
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
            if (j.fl & Fhoisted || ((j.fl & Ffused) && j.op != Op.cmp)) continue;     // (tested later, by the compare; or made in memory)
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
            // an add used only as an address stays one whose operands are registers
            if (j.op == Op.add && j.ty == Ty.i64 && addrUses[u] == uses[u]) continue;
            if (j.a == v && commut && !isConst(j.b)) { j.a = j.b; j.b = v; }
            if (j.b == v || (j.a == v && isCmp)) l.fl |= Ffused;
        }
        // a product whose only use is an add or subtract (not an address, not of a constant) in the same block
        if (fuseMulAdd) foreach (v; blk.first .. blk.last)
        {
            auto j = &ins[v];
            const logical = j.op == Op.and || j.op == Op.or || j.op == Op.xor;
            if ((j.op != Op.add && j.op != Op.sub && !logical) || !(j.fl & Flive) || (j.fl & (Fhoisted | Ffused)) || blockOf[v] != bi) continue;
            if ((j.ty != Ty.i32 && j.ty != Ty.i64) || isVirtual(ins[j.a].op) || isVirtual(ins[j.b].op)) continue;
            if (j.op == Op.add && addrOnly(v)) continue;
            bool mulOk(uint m)
            {
                auto k = &ins[m];
                return k.op == Op.mul && k.ty == j.ty && (k.fl & Flive) && !(k.fl & (Fhoisted | Ffused)) && uses[m] == 1 &&
                    blockOf[m] == bi && m >= blk.first && m < v && ins[k.a].op != Op.frameaddr && ins[k.b].op != Op.frameaddr;
            }
            bool shlOk(uint m)
            {   // a shift by a constant becomes the shifted operand of the instruction
                auto k = &ins[m];
                return (k.op == Op.shl || k.op == Op.shr || k.op == Op.sar || (logical && (k.op == Op.rol || k.op == Op.ror))) && k.ty == j.ty && isConst(k.b) && constVal(k.b) < (j.ty == Ty.i64 ? 64 : 32) && (k.fl & Flive) &&
                    !(k.fl & (Fhoisted | Ffused)) && uses[m] == 1 && blockOf[m] == bi && m >= blk.first && m < v && !isVirtual(ins[k.a].op);
            }
            if (!logical && j.a != j.b && mulOk(j.b)) ins[j.b].fl |= Ffused;
            else if (j.op == Op.add && j.a != j.b && mulOk(j.a)) ins[j.a].fl |= Ffused;
            else if (j.a != j.b && shlOk(j.b)) ins[j.b].fl |= Ffused;
            else if (j.op != Op.sub && j.a != j.b && shlOk(j.a)) ins[j.a].fl |= Ffused;
        }
        bStart[bi] = order.n;
        for (uint p = blk.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) place(p);
        // constants kept in registers come first, after the incoming registers have been read
        bool front = false;
        void placeFront()
        {
            front = true;
            for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) if (ins[h].op == Op.kreg || ins[h].op == Op.greg) place(h);
        }
        foreach (v; blk.first .. blk.last)
        {
            if ((ins[v].fl & Fhoisted) || ins[v].op == Op.phi) continue;
            if (!front && (ins[v].fl & Flive) && ins[v].op != Op.param && ins[v].op != Op.ehreg) placeFront();
            place(v);
        }
        if (!front) placeFront();
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) if (ins[h].op != Op.kreg && ins[h].op != Op.greg) place(h);
        bEnd[bi] = order.n;
        order.push(none);       // the terminator's position
    }
}

/* Bring loads, and stores, of neighbouring places close together, for the instructions that do two at once
 * (AArch64). A load moves up behind the load of its neighbour, a store down in front of the store of its
 * neighbour, past a few instructions that do not touch the same memory.
 */
void pairNeighbours()
{
    enum reach = 10;
    /// what the address of the load or store v is relative to, and how far
    static uint baseOf(uint v, out long off)
    {
        const a = ins[v].a;
        off = cast(int)ins[v].c;
        if (ins[a].op == Op.frameaddr) { off += cast(int)ins[a].a; return 0x8000_0000 | ins[a].c; }
        return ins[a].op == Op.globaddr || (ins[a].fl & Ffused) ? none : a;
    }
    /// can u, a load or store, not touch what v, a store, or the other way round, does?
    static bool apart(uint u, uint v)
    {
        long ou, ov;
        const bu = baseOf(u, ou), bv = baseOf(v, ov);
        return bu != none && bu == bv && (ou + tyBytes(ins[u].ty) <= ov || ov + tyBytes(ins[v].ty) <= ou);
    }
    static bool blocks(uint x, bool store, uint v)
    {   // whether v, a load or a store, may not go past x
        const op = ins[x].op;
        if (op == Op.store || (store && op == Op.load)) return !apart(x, v);
        return op == Op.memcpy || op == Op.trap || op == Op.callhi || isCallLike(ins[x]);
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        const e = bEnd[bi];
        for (uint p = bStart[bi]; p + 2 < e; p++)
        {
            const v = order[p];
            const op = ins[v].op, ty = ins[v].ty;
            if ((op != Op.load && op != Op.store) || ty == Ty.i8 || ty == Ty.i16 || (ins[v].fl & (Fvolatile | Ffused))) continue;
            long off;
            const base = baseOf(v, off);
            const size = tyBytes(ty);
            if (base == none || (off & (size - 1))) continue;
            foreach (q; p + 1 .. p + reach < e ? p + reach : e)
            {
                const u = order[q];
                long o2;
                if (ins[u].op == op && ins[u].ty == ty && !(ins[u].fl & (Fvolatile | Ffused)) && baseOf(u, o2) == base && (o2 - off == size || off - o2 == size))
                {
                    if (op == Op.load)
                    {   // up, behind v
                        bool ok = true;
                        foreach (k; p + 1 .. q) if (blocks(order[k], false, u)) { ok = false; break; }
                        if (!ok) break;
                        for (uint k = q; k > p + 1; k--) { order[k] = order[k - 1]; pos[order[k]] = k; }
                        order[p + 1] = u; pos[u] = p + 1;
                        p++;
                    }
                    else
                    {   // v down, in front of u, unless that one makes a pair with the store before it already
                        const w = order[q - 1];
                        long o3;
                        if (w != v && ins[w].op == op && ins[w].ty == ty && baseOf(w, o3) == base && (o3 - o2 == size || o2 - o3 == size)) break;
                        foreach (k; p .. q - 1) { order[k] = order[k + 1]; pos[order[k]] = k; }
                        order[q - 1] = v; pos[v] = q - 1;
                        if (q - 1 != p) p--;        // (another one is here now)
                        else p++;
                    }
                    break;
                }
                if (op == Op.store ? blocks(u, true, v) : (ins[u].op == Op.memcpy || ins[u].op == Op.trap || isCallLike(ins[u]))) break;
            }
        }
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
    if (ncand && candIdx[v] != 0xFF)
    {
        const c = candIdx[v];
        candUsePos.push(p); candUseNext.push(candUseHead[c]); candUseHead[c] = candUsePos.n - 1;
        if (p == bEnd[useBlk]) candOut[useBlk] |= 1UL << c;
        else if (blockOf[v] != useBlk) candGen[useBlk] |= 1UL << c;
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
    if (coldCallAt != none && pos[v] < coldCallAt) coldCross[v] = 1;
    {
        const d = blkDepth[useBlk];
        const w = 1u << (3 * (d < 5 ? d : 5));
        spillW[v] = spillW[v] + w < spillW[v] ? uint.max : spillW[v] + w;
    }
    /* What leaves a loop that only its header exits sees the values of the header's phis as
     * they are at the header: such a use does not keep the phi's value of the iteration alive
     */
    if (i.op == Op.phi)
    {
        const h = blockOf[v];
        if (!(loopEnd[h] != none && headerExitOnly[h] && B[useBlk].rpo > loopEnd[h]) && e > rend[v]) rend[v] = e;
    }
}

/// want[v]: the phi that v (eventually, through two-address destinations) flows into
private void computeWant()
{
    want.setLen(ins.n);
    foreach (v; 0 .. ins.n) want[v] = none;
    bool anyWant;
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || ins[v].op != Op.phi || (isFloat(ins[v].ty) && noFloatWant)) continue;
        foreach (k; 0 .. ins[v].b) { const o = phiops[ins[v].a + k]; if (!isVirtual(ins[o].op) && (ins[o].fl & Flive) && want[o] == none && o != v) { want[o] = v; anyWant = true; } }
    }
    if (!anyWant)
    {
        candIdx.setLen(ins.n);
        memset(candIdx.p, 0xFF, ins.n);
        ncand = 0;
        return;
    }
    foreach_reverse (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || want[v] == none) continue;
        auto i = &ins[v];
        const fop = (i.op >= Op.fadd && i.op <= Op.fsqrt && i.op != Op.fcmp) || i.op == Op.fpair || i.op == Op.flow;
        if (((i.op < Op.add || i.op > Op.zext) && !fop) || (i.fl & Ffused)) continue;
        const commut = i.op == Op.add || i.op == Op.mul || i.op == Op.and || i.op == Op.or || i.op == Op.xor || i.op == Op.fadd || i.op == Op.fmul;
        if (!isVirtual(ins[i.a].op) && want[i.a] == none && ins[i.a].op != Op.phi) want[i.a] = want[v];
        else if (commut && !isVirtual(ins[i.b].op) && want[i.b] == none && ins[i.b].op != Op.phi) want[i.b] = want[v];
    }
    // the phis that are wanted
    candIdx.setLen(ins.n);
    memset(candIdx.p, 0xFF, ins.n);
    ncand = 0;
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || want[v] == none) continue;
        const ph = want[v];
        if (candIdx[ph] != 0xFF || ins[ph].op != Op.phi) continue;
        if (ncand == 64) break;
        candIdx[ph] = cast(ubyte)ncand++;
    }
    // and those that start with one of them
    foreach (p; 0 .. order.n)
    {
        if (ncand == 64) break;
        const v = order[p];
        if (v == none || ins[v].op != Op.phi || candIdx[v] != 0xFF) continue;
        foreach (k; 0 .. ins[v].b)
            if (candIdx[phiops[ins[v].a + k]] != 0xFF) { candIdx[v] = cast(ubyte)ncand++; break; }
    }
    // and what flows into them
    foreach (p; 0 .. order.n)
    {
        if (ncand == 64) break;
        const v = order[p];
        if (v != none && want[v] != none && candIdx[v] == 0xFF && ins[v].op != Op.phi && !(ins[v].fl & Ffused)) candIdx[v] = cast(ubyte)ncand++;
    }
    if (!ncand) return;
    candGen.setLen(B.n); candOut.setLen(B.n); candDef.setLen(B.n); candIn.setLen(B.n);
    foreach (b; 0 .. B.n) { candGen[b] = 0; candOut[b] = 0; candDef[b] = 0; candIn[b] = 0; }
    foreach (c; 0 .. ncand) candUseHead[c] = none;
    candUseNext.n = 0; candUsePos.n = 0;
    foreach (v; 0 .. ins.n)
        if (candIdx[v] != 0xFF) candDef[blockOf[v]] |= 1UL << candIdx[v];
}

/// Where the wanted phis are live at the start of each block, from their uses noted by useAt
private void candLiveness()
{
    bool changed = true;
    while (changed)
    {
        changed = false;
        foreach_reverse (ri; 0 .. rpoList.n)
        {
            const b = rpoList[ri];
            auto blk = &B[b];
            ulong o = candOut[b];
            foreach (k; 0 .. nsuccs(*blk)) o |= candIn[succ(*blk, k)];
            const n = candGen[b] | (o & ~candDef[b]);
            if (o != candOut[b] || n != candIn[b]) { candOut[b] = o; candIn[b] = n; changed = true; }
        }
    }
}

/// Is the wanted phi ph (see candIdx) needed nowhere that is reached from position p of block b?
private bool deadAfter(uint ph, uint p, uint b)
{
    const c = candIdx[ph];
    if ((candOut[b] >> c) & 1) return false;
    for (uint u = candUseHead[c]; u != none; u = candUseNext[u])
        if (candUsePos[u] > p && candUsePos[u] <= bEnd[b]) return false;
    return true;
}

void liveness()
{
    computeWant();
    scope (exit) if (ncand) candLiveness();
    callsBefore.setLen(order.n + 1);
    coldCross.setLen(ins.n); spillW.setLen(ins.n);
    foreach (v; 0 .. ins.n) { coldCross[v] = 0; spillW[v] = 0; }
    blkDepth.setLen(B.n);
    foreach (b; 0 .. B.n)
    {
        uint d = 0;
        for (uint L = B[b].loop; L != none && d < 255; L = loopParent[L]) d++;
        blkDepth[b] = cast(ubyte)d;
    }
    scope (exit) coldCallAt = none;
    callsW.setLen(order.n + 1);
    uint ncalls = 0, nw = 0;
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        /* The calls of a block that does not continue (a failed check, a throw out of the function)
         * need not be survived by what is live around them in the layout, only by what the block
         * itself uses after them (coldCross)
         */
        const cold = blk.term == Term.exit || blk.term == Term.none;
        const dw = 1u << (3 * (blkDepth[bi] < 5 ? blkDepth[bi] : 5));
        coldCallAt = none;
        foreach (p; bStart[bi] .. bEnd[bi])
        {
            callsBefore[p] = ncalls;
            callsW[p] = nw;
            const v = order[p];
            auto i = &ins[v];
            switch (i.op)
            {
                case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.trap: break;
                case Op.tlsaddr: if (cold) coldCallAt = p; else { ncalls++; nw += dw; } break;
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
                    if (cold) coldCallAt = p; else { ncalls++; nw += dw; }
                    break;
                case Op.load: useAt(i.a, p, bi); break;
                case Op.sel: useAt(i.a, p, bi); useAt(i.b, p, bi); useAt(i.c, p, bi); break;
                default:
                    useAt(i.a, p, bi);
                    if (hasB(i.op)) useAt(i.b, p, bi);
                    break;
            }
        }
        const pe = bEnd[bi];
        callsBefore[pe] = ncalls;
        callsW[pe] = nw;
        coldCallAt = none;
        const fwd = hfaForwarded(bi);
        if (blk.term == Term.br || (blk.term == Term.retv && !fwd) || blk.term == Term.sw) useAt(blk.cond, pe, bi);
        if (blk.term == Term.retv && blk.retHi != none) useAt(blk.retHi, pe, bi);
        if (fwd) foreach (k; 0 .. blk.retHfaN) useAt(hfaRetVal[bi * 4 + k], pe, bi);
    }
    callsBefore[order.n] = ncalls;
    callsW[order.n] = nw;
}

uint bsfU(uint v) { import core.bitop : bsf; return bsf(v); }
uint popcntU(uint v) { uint n = 0; for (; v; v &= v - 1) n++; return n; }

private __gshared
{
    Vec!uint rootOf;        // per value with a register: the phi whose register it shares, or itself
    Vec!uint memberNext;    // the values that share one, as a list from there
    int noPhiChainInit = -1;
}

__gshared bool noPathLive;      // DMD_KERN_NOPATHLIVE: a phi's register is only taken over behind its last use in the layout
__gshared bool noFloatWant;     // DMD_KERN_NOFLOATWANT: floating point values do not take over the registers of phis

/// Linear scan over the layout order. A value that cannot get a register lives in a frame slot for its whole life.
private __gshared int noSpillWInit = -1;
private bool noSpillW()
{
    if (noSpillWInit < 0) { import core.stdc.stdlib : getenv; noSpillWInit = getenv("DMD_KERN_NOSPILLW") !is null; }
    return noSpillWInit != 0;
}

private __gshared int noReloadInit = -1;
private bool noReload()
{
    if (noReloadInit < 0) { import core.stdc.stdlib : getenv; noReloadInit = getenv("DMD_KERN_NORELOAD") !is null; }
    return noReloadInit != 0;
}

private uint spanOf(uint v) { return iend[v] > pos[v] ? iend[v] - pos[v] : 1; }

/// the cost of keeping v in a frame slot: its uses and its definition, weighted by loop depth
private uint spillCost(uint v)
{
    const d = blkDepth[blockOf[v]];
    const w = 1u << (3 * (d < 5 ? d : 5));
    return spillW[v] + w < spillW[v] ? uint.max : spillW[v] + w;
}

void regalloc()
{
    uint[64] act = void; uint nact = 0;
    uint gpFree = gpCallerSaved | gpCalleeSaved, fpFree = fpCallerSaved | fpCalleeSaved;
    usedCallee = 0; usedCalleeF = 0; nSpill = 0;
    homeOf.setLen(ins.n);
    rootOf.setLen(ins.n); memberNext.setLen(ins.n);
    foreach (v; 0 .. ins.n) rootOf[v] = none;
    if (noPhiChainInit < 0) { import core.stdc.stdlib : getenv; noPhiChainInit = getenv("DMD_KERN_NOPHICHAIN") !is null; }
    const noPhiChain = noPhiChainInit != 0;
    foreach (v; 0 .. ins.n) homeOf[v] = -1;
    reloadVals.n = 0;
    // (not where a call may unwind to a landing pad, which would have to load them too)
    bool reloadsOk = !noReload();
    foreach (ri; 0 .. rpoList.n) if (B[rpoList[ri]].term == Term.inv) reloadsOk = false;
    /* cost of keeping v, needed across calls, in a caller-saved register with a home slot: the
     * store where it is made and the loads after the calls
     */
    uint reloadCost(uint v, uint p)
    {
        const d = blkDepth[blockOf[v]];
        uint c = 1u << (3 * (d < 5 ? d : 5));
        if (iend[v] > p + 1) c += callsW[iend[v]] - callsW[p + 1];
        return c;
    }
    bool reloadable(uint v)
    {
        const op = ins[v].op;
        return reloadsOk && op != Op.phi && op != Op.ehreg && op != Op.kreg && op != Op.greg && !(ins[v].fl & Ffused);
    }
    // the floating point registers whose value for v outlives a call: AArch64 keeps the low 64 bits of v8..v15
    uint fpKept(uint v) { return a64 && isVec(ins[v].ty) ? 0 : fpCalleeSaved; }
    int newSlot() { return cast(int)(nSpill++); }
    // hint[v]: the register the only use of v needs it in (an argument of a call, the function's result)
    hint.setLen(ins.n);
    foreach (v; 0 .. ins.n) hint[v] = NOREG;
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none)
        {
            continue;
        }
        if (ins[v].op != Op.call) continue;
        for (uint k = 0; k < ins[v].b; k += 2)
        {
            const o = args[ins[v].a + k], r = args[ins[v].a + k + 1];
            if (r < 64 && !isVirtual(ins[o].op) && uses[o] == 1) hint[o] = cast(ubyte)r;
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        if (blk.term != Term.retv) continue;
        if (retReg1 != noReg && !isVirtual(ins[blk.cond].op) && uses[blk.cond] == 1) hint[blk.cond] = retReg1;
        if (blk.retHi != none && retReg2 != noReg && !isVirtual(ins[blk.retHi].op) && uses[blk.retHi] == 1) hint[blk.retHi] = retReg2;
        const rb = rpoList[ri];
        if (hfaForwarded(rb))
            foreach (k; 0 .. blk.retHfaN)
            {
                const hv = hfaRetVal[rb * 4 + k];
                if (!isVirtual(ins[hv].op) && uses[hv] == 1) hint[hv] = cast(ubyte)(fpBase + k);
            }
    }
    // a constant kept in a register gives it up when registers run out: its uses make it again
    bool isKept(uint w) { return ins[w].op == Op.kreg || ins[w].op == Op.greg; }
    /* what a kept constant costs without its register: it is made again at each use (by the
     * number of instructions, weighted like spill costs by loop depth)
     */
    uint keptCost(uint w)
    {
        uint n = constsWhole ? 1 : 2;     // (an address: adrp, add)
        if (ins[w].op == Op.kreg)
        {
            const c = ins[w].a | (cast(ulong)ins[w].b << 32);
            uint z = 0, o = 0;
            foreach (k; 0 .. 4) { const h = (c >> (16 * k)) & 0xFFFF; if (h) z++; if (h != 0xFFFF) o++; }
            n = constsWhole ? 1 : z < o ? z : o;
            if (n == 0) n = 1;
            if (ins[w].ty == Ty.f32 || ins[w].ty == Ty.f64) n++;
        }
        const x = cast(ulong)spillW[w] * n;
        return x > uint.max ? uint.max : cast(uint)x;
    }
    // give v the register of the kept constant that costs least to make again, if that costs at most limit
    bool evictKept(uint v, bool flt, bool crossing, uint limit)
    {
        uint bk = none, bc = uint.max;
        foreach (k; 0 .. nact)
        {
            const w = act[k];
            const r = regOf[w];
            if (!isKept(w) || (r >= fpBase) != flt) continue;
            if (crossing && !(((flt ? fpKept(v) : gpCalleeSaved) >> (flt ? r - fpBase : r)) & 1)) continue;
            const c = noSpillW ? 0 : keptCost(w);
            if (bk == none || c < bc) { bk = k; bc = c; }
        }
        if (bk == none || bc > limit) return false;
        const w = act[bk];
        regOf[v] = regOf[w]; regOf[w] = NOREG; act[bk] = v;
        return true;
    }
    /* is a better value to spill than b? The one whose uses in loops cost less, then the one that is
     * needed for longer (without weights, DMD_KERN_NOSPILLW: only the latter)
     */
    bool cheaperSpill(uint a, uint b)
    {
        if (!noSpillW)
        {   // per position it frees: a value needed only briefly frees almost nothing
            const ca = cast(ulong)spillCost(a) * spanOf(b), cb = cast(ulong)spillCost(b) * spanOf(a);
            if (ca != cb) return ca < cb;
        }
        return iend[a] > iend[b];
    }
    // may v, needed for longer than the phi ph, have its register all the same? (the register is kept for as long)
    bool outlives(uint v, uint ph)
    {
        if (noPathLive) return false;
        const r = regOf[ph];
        const saved = r >= fpBase ? (fpKept(v) >> (r - fpBase)) & 1 : (gpCalleeSaved >> r) & 1;
        return saved || callsBefore[iend[v]] == callsBefore[iend[ph]];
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
                if (r >= fpBase) fpFree |= 1u << (r - fpBase); else gpFree |= 1u << r;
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
        const crossing = (iend[v] > p + 1 && callsBefore[iend[v]] - callsBefore[p + 1] > 0) || coldCross[v];
        rootOf[v] = v; memberNext[v] = none;
        /* A value on its way into a loop phi takes over the phi's register, which is reserved up to the phi's back
         * edges, once the phi itself is dead, and so does a phi that starts with such a phi (the same variable in
         * an inner loop). All values that share the register are dead where the next one is made.
         */
        if (!(i.fl & Ffused))
        {
            bool join(uint ph)
            {
                const r = rootOf[ph];
                if (r == none || r == v || ins[r].op != Op.phi || regOf[r] == NOREG || (regOf[r] >= fpBase) != flt || iend[r] <= p || pos[r] >= p) return false;
                if (iend[v] > iend[r] && !outlives(v, r)) return false;
                const reg = regOf[r];
                if (coldCross[v] && !(reg >= fpBase ? (fpKept(v) >> (reg - fpBase)) & 1 : (gpCalleeSaved >> reg) & 1)) return false;
                uint n = 0;
                for (uint m = r; m != none; m = memberNext[m])
                {
                    if (++n > 32) return false;
                    // (where it is known: on the ways on from here, else at later positions)
                    if (ncand && candIdx[m] != 0xFF && !noPathLive) { if (!deadAfter(m, p, blockOf[v])) return false; }
                    else if (ins[m].op != Op.phi) { if (iend[m] > p) return false; }
                    else
                    {
                        if (rend[m] > p) return false;
                        // a value computed in the header itself would overwrite what a use after the loop reads
                        const h = blockOf[m];
                        if (blockOf[v] == h && loopEnd[h] != none && iend[m] > bEnd[rpoList[loopEnd[h]]]) return false;
                    }
                    if (blockOf[m] == blockOf[v] && ins[m].op == Op.phi && i.op == Op.phi) return false;
                }
                memberNext[v] = memberNext[r]; memberNext[r] = v; rootOf[v] = r;
                if (iend[v] > iend[r]) iend[r] = iend[v];     // the register stays reserved
                regOf[v] = reg; ins[r].fl |= Fnospill;
                return true;
            }
            bool joined = false;
            if (want[v] != none)
            {
                uint ph = want[v];
                // on the way into a merge phi that is itself on the way into a loop phi
                for (uint steps = 0; steps < 4 && pos[ph] > p && want[ph] != none && ins[want[ph]].op == Op.phi; steps++) ph = want[ph];
                joined = pos[ph] < p && join(ph);
            }
            if (!joined && i.op == Op.phi && !noPhiChain)
                foreach (k; 0 .. i.b)
                {
                    const o = phiops[i.a + k];
                    if (!isVirtual(ins[o].op) && pos[o] < p && regOf[o] != NOREG && join(o)) { joined = true; break; }
                }
            if (joined) continue;
        }
        if (flt)
        {
            const fcand = crossing ? fpFree & fpKept(v) : fpFree;
            if (!fcand)
            {
                // spill the active float value that ends last if it outlives this one
                uint best = none;
                foreach (k; 0 .. nact)
                {
                    const r = regOf[act[k]];
                    // (a phi whose register a value on its way into it has taken over keeps the register)
                    if (r < fpBase || (crossing && !((fpKept(v) >> (r - fpBase)) & 1)) || (ins[act[k]].fl & Fnospill) || isKept(act[k])) continue;
                    if (best == none || cheaperSpill(act[k], act[best])) best = k;
                }
                if (isKept(v))
                {   // made again at its uses, unless that costs more than spilling another value
                    if (!noSpillW && best != none && keptCost(v) > spillCost(act[best]) && !evictKept(v, true, crossing, keptCost(v)))
                    {
                        const w = act[best];
                        regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
                    }
                    continue;
                }
                if (evictKept(v, true, crossing, noSpillW ? uint.max : best != none && spillCost(act[best]) < spillCost(v) ? spillCost(act[best]) : spillCost(v))) continue;
                const rf = fpFree & fpReloadOk;
                if (crossing && rf && reloadable(v))
                {
                    const rc = reloadCost(v, p);
                    if (rc < spillCost(v) && (best == none || rc < spillCost(act[best])))
                    {
                        const r = cast(ubyte)(fpBase + bsfU(rf));
                        fpFree &= ~(1u << (r - fpBase));
                        regOf[v] = r; homeOf[v] = newSlot(); reloadVals.push(v); act[nact++] = v;
                        continue;
                    }
                }
                if (best != none && cheaperSpill(act[best], v))
                {
                    const w = act[best];
                    regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
                }
                else slotOf[v] = newSlot();
                continue;
            }
            uint hint = NOREG;
            if (i.op == Op.param && i.c >= fpBase && i.c < fpBase + 32 && (fcand >> (i.c - fpBase)) & 1) hint = i.c;
            if (.hint[v] != NOREG && .hint[v] >= fpBase && (fcand >> (.hint[v] - fpBase)) & 1) hint = .hint[v];
            else
            if (((i.op >= Op.fadd && i.op <= Op.fsqrt && i.op != Op.fcmp) || i.op == Op.fpair || i.op == Op.flow) && !isVirtual(ins[i.a].op) && regOf[i.a] >= fpBase && regOf[i.a] != NOREG && (fcand >> (regOf[i.a] - fpBase)) & 1) hint = regOf[i.a];
            const r = hint != NOREG ? hint : cast(ubyte)(fpBase + ((fcand & fpCallerSaved) ? bsfU(fcand & fpCallerSaved) : bsfU(fcand)));
            fpFree &= ~(1u << (r - fpBase));
            usedCalleeF |= (1u << (r - fpBase)) & fpCalleeSaved;
            regOf[v] = cast(ubyte)r; act[nact++] = v;
            continue;
        }
        uint cand = crossing ? gpFree & gpCalleeSaved : gpFree;
        if (cand)
        {
            uint r = NOREG;
            // prefer the register its use needs, the register of an operand that dies here, or the incoming argument register
            if (hint[v] < fpBase && (cand >> hint[v]) & 1) r = hint[v];
            else if (i.op == Op.phi)
            {
                foreach (k; 0 .. i.b) { const o = phiops[i.a + k]; if (!isVirtual(ins[o].op) && pos[o] < p && regOf[o] < fpBase && (cand >> regOf[o]) & 1) { r = regOf[o]; break; } }
            }
            else if (i.op == Op.param) { if (i.c < fpBase && (cand >> i.c) & 1) r = i.c; }
            else if (i.op >= Op.add && i.op <= Op.zext)
            {
                const o = i.a;
                if (!isVirtual(ins[o].op) && !(ins[o].fl & Ffused) && regOf[o] < fpBase && (cand >> regOf[o]) & 1) r = regOf[o];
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
            if (r >= fpBase || (crossing && !((gpCalleeSaved >> r) & 1)) || (ins[act[k]].fl & Fnospill) || isKept(act[k])) continue;
            if (best == none || cheaperSpill(act[k], act[best])) best = k;
        }
        if (isKept(v))
        {   // made again at its uses, unless that costs more than spilling another value
            if (!noSpillW && best != none && keptCost(v) > spillCost(act[best]) && !evictKept(v, false, crossing, keptCost(v)))
            {
                const w = act[best];
                regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
            }
            continue;
        }
        if (evictKept(v, false, crossing, noSpillW ? uint.max : best != none && spillCost(act[best]) < spillCost(v) ? spillCost(act[best]) : spillCost(v))) continue;
        const rg = gpFree & gpReloadOk;
        if (crossing && rg && reloadable(v))
        {
            const rc = reloadCost(v, p);
            if (rc < spillCost(v) && (best == none || rc < spillCost(act[best])))
            {
                const r = bsfU(rg);
                gpFree &= ~(1u << r);
                regOf[v] = cast(ubyte)r; homeOf[v] = newSlot(); reloadVals.push(v); act[nact++] = v;
                continue;
            }
        }
        if (best != none && cheaperSpill(act[best], v))
        {
            const w = act[best];
            regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v;
        }
        else slotOf[v] = newSlot();
    }
    shareSlots();
}

/* A phi in a frame slot and those of its operands that are in frame slots share one slot when
 * no two of them are needed at the same time, which leaves no move on those edges: the values
 * of a variable that did not get a register then stay in one place
 */
__gshared Vec!uint slotHead, slotNext;      // the values in each slot, as a list
private void shareSlots()
{
    import core.stdc.stdlib : getenv;
    __gshared int off = -1;
    if (off < 0) off = getenv("DMD_KERN_NOSHARE") !is null;
    if (off || !nSpill) return;
    slotHead.setLen(nSpill);
    foreach (k; 0 .. nSpill) slotHead[k] = none;
    slotNext.setLen(ins.n);
    bool any = false;
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || slotOf[v] < 0 || regOf[v] != NOREG) continue;
        slotNext[v] = slotHead[slotOf[v]];
        slotHead[slotOf[v]] = v;
        if (ins[v].op == Op.phi) any = true;
    }
    if (!any) return;
    // is a no longer needed where b, which comes later in the layout, is made?
    static bool before(uint a, uint b)
    {
        uint e = iend[a];
        if (ins[a].op == Op.phi)
        {   // the place of a loop's phi is kept to the end of the loop for what did get a register only
            const h = blockOf[a];
            // (but not for what is made in the header itself when the phi is read after the loop:
            // that read sees the phi as it is when the header is left)
            if (loopEnd[h] != none && pos[b] < bEnd[rpoList[loopEnd[h]]]
                && (blockOf[b] != h || iend[a] <= bEnd[rpoList[loopEnd[h]]])) e = rend[a];
        }
        return e <= pos[b];
    }
    static bool apart(uint a, uint b) { return pos[a] < pos[b] ? before(a, b) : before(b, a); }
    foreach (p; 0 .. order.n)
    {
        const v = order[p];
        if (v == none || ins[v].op != Op.phi || slotOf[v] < 0 || regOf[v] != NOREG) continue;
        const flt = isFloatVal(v);
        foreach (k; 0 .. ins[v].b)
        {
            const o = phiops[ins[v].a + k];
            if (isVirtual(ins[o].op) || regOf[o] != NOREG || slotOf[o] < 0 || slotOf[o] == slotOf[v] || isFloatVal(o) != flt) continue;
            const sv = slotOf[v], so = slotOf[o];
            bool ok = true;
            uint n = 0;
            for (uint a = slotHead[sv]; a != none && ok; a = slotNext[a])
                for (uint b = slotHead[so]; b != none; b = slotNext[b])
                    if (++n > 400 || !apart(a, b)) { ok = false; break; }
            if (!ok) continue;
            {
                __gshared int mx = -2, cnt;
                if (mx == -2) { auto e = getenv("DMD_KERN_SHAREMAX"); import core.stdc.stdlib : atoi; mx = e ? atoi(e) : -1; }
                if (mx >= 0)
                {
                    if (cnt >= mx) continue;
                    cnt++;
                    if (cnt == mx) { import core.stdc.stdio : printf; printf("SHARE phi %u (slot %d, pos %u end %u rend %u blk %u) with %u (slot %d, pos %u end %u op %d blk %u)\n", v, sv, pos[v], iend[v], rend[v], blockOf[v], o, so, pos[o], iend[o], cast(int)ins[o].op, blockOf[o]); }
                }
            }
            // the values of o's slot join v's
            uint last = none;
            for (uint b = slotHead[so]; b != none; b = slotNext[b]) { slotOf[b] = sv; last = b; }
            slotNext[last] = slotHead[sv];
            slotHead[sv] = slotHead[so];
            slotHead[so] = none;
        }
    }
}

uint locOf(uint v) { return regOf[v] != NOREG ? regOf[v] : 0x100 + slotOf[v]; }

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
/// Whether calls are still left once the passes ran (folding can remove all of them, such as bounds checks)
void callsLeft()
{
    if (!hasCalls) return;
    foreach (v; order[]) if (v != none && (ins[v].op == Op.call || ins[v].op == Op.tlsaddr)) return;
    hasCalls = false;
}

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
bool isTrampoline(uint b) { return trampolines[b] != 0; }
private bool isTrampoline2(uint b) { return bStart[b] == bEnd[b] && B[b].term == Term.jmp && B[b].s0 != b && !hasPhiMoves(b, B[b].s0); }
private __gshared Vec!ubyte trampolines;
/// Find the trampolines, once the registers are allocated (before the code is emitted)
void findTrampolines()
{
    trampolines.setLen(B.n);
    foreach (b; 0 .. B.n) trampolines[b] = 0;
    foreach (ri; 0 .. rpoList.n) { const b = rpoList[ri]; trampolines[b] = isTrampoline2(b); }
    // where each leads: backwards, as most jump on to a later block. One of those that only lead around stays.
    trampTo.setLen(B.n);
    foreach (b; 0 .. B.n) trampTo[b] = none;
    foreach_reverse (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (!trampolines[b] || trampTo[b] != none) continue;
        uint t = b, n = 0;
        while (trampolines[t] && trampTo[t] == none && n++ <= rpoList.n) t = B[t].s0;
        if (trampolines[t] && trampTo[t] == none) trampolines[t] = 0;
        else if (trampolines[t]) t = trampTo[t];
        for (uint x = b; trampolines[x] && trampTo[x] == none; x = B[x].s0) trampTo[x] = t;
    }
}
private __gshared Vec!uint trampTo;     // per trampoline: where it leads

__gshared Vec!uint emitOrder;       // the reachable blocks in the order of the code
/* The code follows the layout the registers were allocated for, but a loop whose last block only jumps back
 * to the header is turned around so that it ends in one of its exits, where there is one everybody
 * passes: that leaves one jump less each time around. Call after findTrampolines().
 */
void orderBlocks()
{
    import core.stdc.stdlib : getenv;
    __gshared int off = -1;
    if (off < 0) off = getenv("DMD_KERN_NOTURN") !is null;
    emitOrder.setLen(rpoList.n);
    foreach (ri; 0 .. rpoList.n) emitOrder[ri] = rpoList[ri];
    if (off) return;
    bool any = false;
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (B[b].term == Term.inv) return;      // (the tables of landing pads are in the order of the layout)
        if (B[b].loop == b) any = true;
    }
    if (!any) return;
    __gshared Vec!uint tmp;
    foreach_reverse (ri; 1 .. rpoList.n)        // inner loops first
    {
        const h = rpoList[ri];
        if (B[h].loop != h || isTrampoline(h)) continue;
        const end = loopEnd[h];
        uint t = end;
        while (t > ri && isTrampoline(emitOrder[t])) t--;
        const T = emitOrder[t];
        if (t == ri || emitOrder[ri] != h || B[T].term != Term.jmp || thread(B[T].s0) != h) continue;
        if (B[h].term == Term.br && (ins[B[h].cond].fl & Ffused) && testOnly(h) && !hasPhiMoves(h, B[h].s0) && !hasPhiMoves(h, B[h].s1)) continue;     // (gets a copy of the test)
        uint after = end + 1;
        while (after < emitOrder.n && isTrampoline(emitOrder[after])) after++;
        const next = after < emitOrder.n ? emitOrder[after] : none;
        bool inside(uint b) { return B[b].rpo >= ri && B[b].rpo <= end; }
        uint best = none;
        foreach_reverse (k; ri .. t)
        {
            const x = emitOrder[k];
            auto b = &B[x];
            if (b.term != Term.br || b.s0 == b.s1 || b.loop != h || isTrampoline(x)) continue;
            const in0 = inside(b.s0), in1 = inside(b.s1);
            if (in0 == in1 || !dominates(x, T)) continue;
            const on = in0 ? b.s0 : b.s1, exit = in0 ? b.s1 : b.s0;
            uint y = k + 1;
            while (y < t && isTrampoline(emitOrder[y])) y++;
            if (thread(on) != emitOrder[y]) continue;
            if (thread(exit) == next) { best = k; break; }
            if (best == none) best = k;
        }
        if (best == none) continue;
        tmp.n = 0;
        foreach (k; best + 1 .. end + 1) tmp.push(emitOrder[k]);
        foreach (k; ri .. best + 1) tmp.push(emitOrder[k]);
        foreach (k; 0 .. tmp.n) emitOrder[ri + k] = tmp[k];
    }
}

uint thread(uint b) { return isTrampoline(b) ? trampTo[b] : b; }

/// Cases of a switch with successive values that go to the same place
struct SwRun { long lo, hi; uint tgt; bool moves; }     // moves: the edge to tgt has phi moves
private __gshared Vec!uint blkSels;      // fuse: the selects of a block
__gshared Vec!SwRun swRuns;     // of the switch at hand, in the order of their values

/// Find the runs of the switch that ends block bi
void findRuns(uint bi)
{
    auto blk = &B[bi];
    const ncase = blk.s1 - 1;
    swRuns.setLen(ncase);
    foreach (k; 0 .. ncase)
    {
        const x = swval[blk.s0 + 1 + k];
        const t = swsucc[blk.s0 + 1 + k];
        const m = hasPhiMoves(bi, t);
        swRuns[k] = SwRun(x, x, m ? t : thread(t), m);
    }
    for (uint gap = ncase / 2; gap; gap /= 2)
        foreach (i; gap .. ncase)
        {
            const t = swRuns[i];
            uint j = i;
            for (; j >= gap && swRuns[j - gap].lo > t.lo; j -= gap) swRuns[j] = swRuns[j - gap];
            swRuns[j] = t;
        }
    uint n = 0;
    foreach (k; 0 .. ncase)
    {
        const r = swRuns[k];
        if (n && r.tgt == swRuns[n - 1].tgt && r.moves == swRuns[n - 1].moves && r.lo - 1 == swRuns[n - 1].hi) swRuns[n - 1].hi = r.hi;
        else swRuns[n++] = r;
    }
    swRuns.n = n;
}

/// Whether a jump through a table is better for these runs than a search
bool useJumpTable(uint ncase)
{
    if (ncase < 6 || swRuns.n < 4) return false;
    const ulong range = cast(ulong)(swRuns[swRuns.n - 1].hi - swRuns[0].lo) + 1;
    return range != 0 && range <= 8UL * ncase && range <= 2048;
}

/// Write the exception handling table of sfunc from ehSites
void writeEhTable(Symbol* sfunc)
{
    cgstate.usednteh = 0;
    if (ehSites.n)
    {
        import dmd.backend.dwarfeh : dwehtable, DwEhTableEntry, actionTableInsert, writeDwarfEh;
        import dmd.backend.dwarfdbginf : dwarf_except_table_begin;
        import dmd.common.outbuffer : OutBuffer;
        cgstate.usednteh = EHtry;
        int eseg;
        OutBuffer* buf = dwarf_except_table_begin(sfunc, eseg);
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
}

/* A constant that takes several instructions to make, or the address of a global, that is used
 * more than once is made once, in a register, in the block that dominates its uses. With loopsOnly
 * only for uses in a loop, and an address not for memory accessed right there (x86-64).
 * `costOf` gives the number of instructions one is made by.
 */
void keepConstants(bool loopsOnly, uint function(uint) nothrow costOf)
{
    import core.stdc.stdlib : getenv, atoi;
    __gshared int threshold = -1;
    if (threshold < 0) { auto e = getenv("DMD_KERN_KREG"); threshold = e ? atoi(e) : 2; }
    if (threshold == 0) return;
    __gshared Vec!uint ncd;
    __gshared Vec!ubyte inLoopOnly;     // kept only if its uses are in a loop: it is made before the loop
    ncd.setLen(ins.n); inLoopOnly.setLen(ins.n);
    bool any = false;
    foreach (v; 0 .. ins.n)
    {
        ncd[v] = none;
        inLoopOnly[v] = 0;
        auto i = &ins[v];
        if (!(i.fl & Flive) || v >= uses.n || !uses[v]) continue;     // (made after the uses were counted: a register for the frame)
        if (i.op != Op.konst && i.op != Op.globaddr) continue;
        const cost = costOf(v);
        if (!cost) continue;
        ncd[v] = none - 1; any = true;
        inLoopOnly[v] = loopsOnly || uses[v] < 2 || (i.op == Op.konst && (uses[v] - 1) * cost < threshold);
        if (i.op == Op.konst && cost == 1 && (uses[v] > 1 || constVal(v) <= 0xFFFF)) inLoopOnly[v] = 1 | 4;     // (and only for what needs it in a register)
    }
    if (!any) return;
    // (a memory access right at an address does not need it in a register on x86-64)
    void use(uint v, uint b, bool direct = false)
    {
        if (ncd[v] == none) return;
        if (!direct && B[b].loop != none) inLoopOnly[v] |= 2;
        if (ncd[v] == none - 1) { ncd[v] = b; return; }
        uint a = ncd[v];
        while (a != b)
        {
            if (B[a].rpo > B[b].rpo) a = B[a].idom; else b = B[b].idom;
        }
        ncd[v] = a;
    }
    void operands(uint v, uint bi)
    {
        auto i = &ins[v];
        if (!(i.fl & Flive)) return;
        switch (i.op)
        {
            case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.frameaddr: case Op.globaddr: case Op.kreg: case Op.greg: case Op.tlsaddr: case Op.trap: break;
            case Op.phi:
            {
                uint k = 0;
                for (uint e = B[bi].predHead; e != none; e = edges[e].next, k++)
                    if (B[edges[e].from].reach) use(phiops[i.a + k], edges[e].from);
                break;
            }
            case Op.call:
                for (uint k = 0; k < i.b; k += 2) use(args[i.a + k], bi);
                if (!calls[i.c].sym) use(calls[i.c].target, bi);
                break;
            case Op.load: use(i.a, bi, true); break;
            case Op.store:
                use(i.a, bi, true);
                use(i.b, bi);
                break;
            case Op.sel: use(i.a, bi); use(i.b, bi); use(i.c, bi); break;
            case Op.mul: case Op.umulh: case Op.smulh: case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
                inLoopOnly[i.a] &= ~4; inLoopOnly[i.b] &= ~4;       // (no immediate operands)
                goto default;
            default:
                use(i.a, bi);
                if (hasB(i.op)) use(i.b, bi);
                break;
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        for (uint p = blk.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) operands(p, bi);
        foreach (v; blk.first .. blk.last) if (!(ins[v].fl & Fhoisted) && ins[v].op != Op.phi) operands(v, bi);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) operands(h, bi);
        const fwd = hfaForwarded(bi);
        if (blk.term == Term.br || (blk.term == Term.retv && !fwd) || blk.term == Term.sw) use(blk.cond, bi);
        if (blk.term == Term.retv && blk.retHi != none) use(blk.retHi, bi);
        if (fwd) foreach (k; 0 .. blk.retHfaN) use(hfaRetVal[bi * 4 + k], bi);
    }
    hoistNext.setLen(ins.n);
    foreach (v; 0 .. ins.n)
    {
        uint target = ncd[v];
        if (target >= none - 1 || (inLoopOnly[v] & 4)) continue;
        // out of the loops it is used in
        bool lifted = false;
        for (uint L = B[target].loop; L != none && preheader[L] != none; L = B[target].loop) { target = preheader[L]; lifted = true; }
        if ((inLoopOnly[v] & 1) && !lifted) continue;
        auto i = &ins[v];
        if (loopsOnly && i.op == Op.globaddr && !(inLoopOnly[v] & 2)) continue;
        i.op = i.op == Op.konst ? Op.kreg : Op.greg;
        i.fl |= Fhoisted; blockOf[v] = target; hoistNext[v] = none;
        if (B[target].hoistTail == none) B[target].hoistHead = v; else hoistNext[B[target].hoistTail] = v;
        B[target].hoistTail = v;
    }
}

/// Is this instruction the address of a frame object that is kept in a register (see keepFrameAddresses)?
bool isFrameReg(ref Ins i) { return i.op == Op.greg && i.b == none; }

/* The address of a frame object that a loop adds an index to is made once, before the loop. (For AArch64,
 * which has no addressing mode with the stack pointer, an offset and an index.)
 */
void keepFrameAddresses()
{
    enum most = 8;
    uint[3][most] made = void;      // object, offset, register
    uint[most] where = void;
    uint n = 0;
    const n0 = ins.n;
    foreach (v; 0 .. n0)
    {
        if (ins[v].op != Op.add || !(ins[v].fl & Flive)) continue;
        const bi = blockOf[v];
        if (B[bi].loop == none) continue;
        const onB = ins[ins[v].b].op == Op.frameaddr;
        const f = onB ? ins[v].b : ins[v].a, x = onB ? ins[v].a : ins[v].b;
        if (ins[f].op != Op.frameaddr || isVirtual(ins[x].op)) continue;
        uint at = bi;
        for (uint L = B[at].loop; L != none && preheader[L] != none; L = B[at].loop) at = preheader[L];
        if (at == bi) continue;
        uint r = none;
        foreach (k; 0 .. n) if (made[k][0] == ins[f].c && made[k][1] == ins[f].a && where[k] == at) r = made[k][2];
        if (r == none)
        {
            if (n == most) return;
            const save = cur;
            cur = at;
            r = emitRaw(Op.greg, Ty.i64, ins[f].a, none, ins[f].c, Flive | Fhoisted);
            cur = save;
            hoistNext.setLen(ins.n);
            hoistNext[r] = none;
            if (B[at].hoistTail == none) B[at].hoistHead = r; else hoistNext[B[at].hoistTail] = r;
            B[at].hoistTail = r;
            made[n] = [ins[f].c, ins[f].a, r]; where[n++] = at;
        }
        if (onB) ins[v].b = r; else ins[v].a = r;
    }
}

/// The constants that did not get a register are made where they are used
void remakeConstants()
{
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if ((i.op == Op.kreg || i.op == Op.greg) && (i.fl & Flive) && regOf[v] == NOREG)
            i.op = i.op == Op.kreg ? Op.konst : isFrameReg(*i) ? Op.frameaddr : Op.globaddr;
    }
}
