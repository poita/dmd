/// Backend kernel prototype, part 3: layout, live intervals, linear-scan register allocation and x86-64 emission.
module kcg;
import kssa, kopt, kir;

enum : ubyte { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, NOREG = 0xFF }
// rax, rcx, rdx and r11 are scratch (never allocated); xmm14 and xmm15 are scratch
enum uint gpCallerSaved = (1 << RSI) | (1 << RDI) | (1 << R8) | (1 << R9) | (1 << R10);
enum uint gpCalleeSaved = (1 << RBX) | (1 << RBP) | (1 << R12) | (1 << R13) | (1 << R14) | (1 << R15);
enum uint xmmAlloc = 0x3FFF;
immutable ubyte[6] argRegs = [RDI, RSI, RDX, RCX, R8, R9];

__gshared
{
    Vec!uint order;          // live instructions in emission order
    Vec!uint pos;            // per instruction: index in order
    Vec!uint iend;           // per instruction: last position where its value is needed
    Vec!uint want, takenUntil;
    Vec!uint rend;           // per phi: last real use, before the extension over its loop
    Vec!ubyte regOf;         // per instruction: register (xmm registers as 16 + n), or NOREG
    Vec!int slotOf;          // per instruction: frame offset when spilled, else -1
    Vec!uint bStart, bEnd;   // per block: positions
    Vec!uint callsBefore;    // per position: number of call-like instructions at earlier positions
    Vec!int frameOff;        // per local symbol
    Vec!uint blockLabel;     // per block: code offset
    Vec!ubyte code;
    struct Fix { uint at; uint blk; }
    Vec!Fix fixups;
    struct Reloc { uint at; uint glob; ubyte kind; }   // kind 0: call rel32, 1: data rip-relative, 2: opaque helper
    Vec!Reloc relocs;
    uint frameSize, usedCallee, spillBase, nSpill;
    ulong statFusedLoad;
    ulong statSpills, statMoves, statCodeBytes, statFusedCmp, statFusedAddr;
}

bool isCallLike(ref Ins i) { return i.op == Op.call || i.op == Op.opaque || (i.op == Op.memcpy && i.c > 32); }
bool producesValue(ref Ins i)
{
    if (i.fl & Ffused) return false;
    switch (i.op) { case Op.store: case Op.memcpy: case Op.nop: case Op.copy: case Op.konst: case Op.frameaddr: case Op.globaddr: return false;
        case Op.call: case Op.opaque: return i.ty != Ty.none; default: return true; }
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
        if (i.op == Op.add && addrUses[v] == uses[v] && !isVirtual(ins[i.b].op))
        {
            i.fl |= Ffused; statFusedAddr++;
            return;
        }
        if (i.fl & Ffused) return;
        pos[v] = order.n; iend[v] = order.n; regOf[v] = NOREG; slotOf[v] = -1;
        order.push(v);
    }
    // a shift that only scales the index of fused addresses becomes part of the addressing mode
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if ((i.fl & Flive) && i.op == Op.add && addrUses[v] == uses[v] && ins[i.b].op == Op.shl) addrUses[i.b]++;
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
        // a load whose only use is the next instruction becomes that instruction's memory operand
        if (blk.term == Term.br)
        {
            const c = blk.cond;
            if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && uses[c] == 1 && blockOf[c] == bi && !(ins[c].fl & Fhoisted)) { ins[c].fl |= Ffused; statFusedCmp++; }
        }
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
                if (j.op == Op.add && addrUses[x] == uses[x] && !isVirtual(ins[j.b].op)) return true;
                return false;
            }
            while (u < blk.last && skippable(u)) u++;
            if (u >= blk.last) continue;
            auto j = &ins[u];
            if (j.fl & Fhoisted) continue;
            const isCmp = j.op == Op.cmp || j.op == Op.fcmp;
            if (isCmp && (j.fl & Ffused))
            {   // emitted with the branch: nothing may come in between
                uint x = u + 1;
                while (x < blk.last && skippable(x)) x++;
                if (x < blk.last) continue;
            }
            const commut = j.op == Op.add || j.op == Op.mul || j.op == Op.and || j.op == Op.or || j.op == Op.xor || j.op == Op.fadd || j.op == Op.fmul;
            const okOp = commut || j.op == Op.sub || j.op == Op.fsub || j.op == Op.fdiv || isCmp;
            if (!okOp || j.ty != l.ty || j.a == j.b || (j.op == Op.add && addrUses[u] == uses[u])) continue;
            if (j.op == Op.fcmp && j.b != v) continue;
            if (j.a == v && commut && !isConst(j.b)) { j.a = j.b; j.b = v; }
            if (j.b == v || (j.a == v && j.op == Op.cmp)) { l.fl |= Ffused; statFusedLoad++; }
        }
        bStart[bi] = order.n;
        for (uint p = blk.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) place(p);
        foreach (v; blk.first .. blk.last) if (!(ins[v].fl & Fhoisted) && ins[v].op != Op.phi) place(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) place(h);
        bEnd[bi] = order.n;
        order.push(none);       // the terminator's position
    }
}

private void useAt(uint v, uint p, uint useBlk)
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
                case Op.param: break;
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
                case Op.call: case Op.opaque: foreach (k; 0 .. i.b) useAt(args[i.a + k], p, bi); ncalls++; break;
                case Op.load: useAt(i.a, p, bi); break;
                case Op.memcpy: useAt(i.a, p, bi); useAt(i.b, p, bi); if (i.c > 32) ncalls++; break;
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
        const flt = isFloat(i.ty);
        if (i.op == Op.phi)
        {   // a phi at a loop header keeps its register until the moves on the back edges
            rend[v] = iend[v];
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
                    regOf[v] = regOf[w]; regOf[w] = NOREG; slotOf[w] = newSlot(); act[best] = v; statSpills++;
                }
                else { slotOf[v] = newSlot(); statSpills++; }
                continue;
            }
            import core.bitop : bsf;
            uint hint = NOREG;
            if (i.op == Op.param && i.a < 8 && (xmmFree >> i.a) & 1) hint = 16 + i.a;
            if (i.op >= Op.fadd && i.op <= Op.funary && !isVirtual(ins[i.a].op) && regOf[i.a] >= 16 && regOf[i.a] != NOREG && (xmmFree >> (regOf[i.a] - 16)) & 1) hint = regOf[i.a];
            const r = hint != NOREG ? hint : cast(ubyte)(16 + bsf(xmmFree));
            xmmFree &= ~(1u << (r - 16));
            regOf[v] = cast(ubyte)r; act[nact++] = v;
            continue;
        }
        // a value on its way into a loop phi takes over the phi's register once the phi itself is dead:
        // the phi keeps the register reserved up to its back edges
        if (want[v] != none && !(i.fl & Ffused))
        {
            const ph = want[v];
            if (pos[ph] < p && regOf[ph] < 16 && rend[ph] <= p && takenUntil[ph] <= p && iend[v] <= iend[ph] && iend[ph] > p
                && (i.op != Op.phi || phiTakeoverOk(v, ph, p)))
            {
                regOf[v] = regOf[ph]; ins[ph].fl |= Fnospill; takenUntil[ph] = iend[v];
                if (i.op == Op.phi) rend[v] = iend[v];
                continue;
            }
        }
        uint cand = crossing ? gpFree & gpCalleeSaved : gpFree;
        if (cand)
        {
            import core.bitop : bsf;
            uint r = NOREG;
            // prefer the register of an operand that dies here, or the incoming argument register
            if (i.op == Op.phi)
            {
                foreach (k; 0 .. i.b) { const o = phiops[i.a + k]; if (!isVirtual(ins[o].op) && pos[o] < p && regOf[o] < 16 && (cand >> regOf[o]) & 1) { r = regOf[o]; break; } }
            }
            else if (i.op == Op.param) { if (i.a < 6 && (cand >> argRegs[i.a]) & 1) r = argRegs[i.a]; }
            else if (i.op >= Op.add && i.op <= Op.zext)
            {
                const o = i.a;
                if (!isVirtual(ins[o].op) && !(ins[o].fl & Ffused) && regOf[o] < 16 && (cand >> regOf[o]) & 1) r = regOf[o];
            }
            if (r == NOREG) r = (cand & gpCallerSaved) ? bsf(cand & gpCallerSaved) : bsf(cand);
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
        statSpills++;
    }
}

// ---------------------------------------------------------------- x86-64 encoder

struct Mem { ubyte base = NOREG, index = NOREG, scale; int disp; uint glob = none; }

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
    if (m.glob != none)
    {   // rip-relative
        b8(((reg & 7) << 3) | 5);
        relocs.push(Reloc(code.n, m.glob, 1));
        b32(m.disp);
        return;
    }
    const b = m.base & 7;
    const needSib = m.index != NOREG || b == RSP;
    uint mod = m.disp == 0 && b != RBP ? 0 : (m.disp >= -128 && m.disp <= 127) ? 1 : 2;
    b8((mod << 6) | ((reg & 7) << 3) | (needSib ? 4 : b));
    if (needSib) b8((m.scale << 6) | ((m.index == NOREG ? 4 : m.index & 7) << 3) | b);
    if (mod == 1) b8(m.disp); else if (mod == 2) b32(m.disp);
}

void movRR(uint d, uint s, bool w = true) { if (d != s) { rr(0, 0x89, w, s, d); statMoves++; } }
void movImm(uint d, ulong v, ubyte ty)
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

/// A general register holding v, materialising constants, addresses and spilled values in `scratch`
uint gp(uint v, uint scratch)
{
    auto i = &ins[v];
    switch (i.op)
    {
        case Op.konst: movImm(scratch, constVal(v), i.ty); return scratch;
        case Op.frameaddr: rm(0, 0x8D, true, scratch, Mem(RSP, NOREG, 0, frameOff[i.c] + cast(int)i.a)); return scratch;
        case Op.globaddr: rm(0, 0x8D, true, scratch, Mem(NOREG, NOREG, 0, cast(int)i.a, i.c)); return scratch;
        default: break;
    }
    if (i.fl & Ffused)
    {   // a fused address needed as a value (cannot happen by construction, but be safe)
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
        movImm(RAX, constVal(v), Ty.i64); rr(0x66, 0x0F6E, true, scratch - 16, RAX); return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    fload(scratch, slotMem(slotOf[v]), i.ty);
    return scratch;
}
/// Register the result of v is computed into; finish() stores it if v lives in the frame
uint dst(uint v) { return regOf[v] != NOREG ? regOf[v] : isFloat(ins[v].ty) ? 30 : RAX; }
void finish(uint v, uint r)
{
    if (regOf[v] != NOREG) return;
    if (isFloat(ins[v].ty)) fstore(slotMem(slotOf[v]), r, ins[v].ty);
    else rm(0, 0x89, true, r, slotMem(slotOf[v]));
}

Mem addrMem(uint base, int off)
{
    auto i = &ins[base];
    if (i.op == Op.frameaddr) return Mem(RSP, NOREG, 0, frameOff[i.c] + cast(int)i.a + off);
    if (i.op == Op.globaddr) return Mem(NOREG, NOREG, 0, cast(int)i.a + off, i.c);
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
immutable ubyte[10] fccTab = [0x4, 0x5, 0x2, 0x6, 0x7, 0x3, 0x2, 0x6, 0x7, 0x3];   // after ucomis: unsigned-style flags

void emitCmp(uint v)        // sets the flags for compare instruction v
{
    auto i = &ins[v];
    if (i.op == Op.fcmp)
    {
        const a = fp(i.a, 30);
        if (memOp(i.b)) { rm(i.ty == Ty.f64 ? 0x66 : 0, 0x0F2E, false, a - 16, loadMem(i.b)); return; }
        const b = fp(i.b, 31);
        rr(i.ty == Ty.f64 ? 0x66 : 0, 0x0F2E, false, a - 16, b - 16);
        return;
    }
    const w = i.ty == Ty.i64;
    if (memOp(i.a))
    {   // cmp [mem], imm or reg
        auto m = loadMem(i.a);
        if (isConst(i.b) && sconstVal(i.b) == cast(int)sconstVal(i.b))
        {
            const c = cast(int)sconstVal(i.b);
            if (c >= -128 && c <= 127) { rm(0, 0x83, w, 7, m); b8(c); } else { rm(0, 0x81, w, 7, m); b32(c); }
            return;
        }
        rm(0, 0x39, w, gp(i.b, R11), m);
        return;
    }
    if (memOp(i.b)) { const a = gp(i.a, RAX); rm(0, 0x3B, w, a, loadMem(i.b)); return; }
    const a = gp(i.a, RAX);
    const pfx = i.ty == Ty.i16 ? 0x66 : 0;
    if (isConst(i.b))
    {
        const c = sconstVal(i.b);
        if (c == 0 && i.ty >= Ty.i32) { rr(0, 0x85, w, a, a); return; }
        if (i.ty == Ty.i8) { rr(0, 0x80, false, 7, a, true); b8(cast(uint)c); return; }
        if (c == cast(int)c)
        {
            if (c >= -128 && c <= 127) { rr(pfx, 0x83, w, 7, a); b8(cast(uint)c); }
            else { rr(pfx, 0x81, w, 7, a); if (pfx) { b8(cast(uint)c); b8(cast(uint)c >> 8); } else b32(cast(uint)c); }
            return;
        }
    }
    const b = gp(i.b, R11);
    if (i.ty == Ty.i8) rr(0, 0x38, false, b, a, true); else rr(pfx, 0x39, w, b, a);
}

struct Move { uint d; uint s; }     // d: destination register or 0x100 + slot; s: source value, or 0x8000_0000 + physical register
__gshared Vec!Move moves;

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
        if (!(s & 0x8000_0000) && isFloat(ins[s].ty)) { fstore(slotMem(slot), fp(s, 31), ins[s].ty); }
        else { const r = (s & 0x8000_0000) ? s & 0xFF : gp(s, RAX); if (r >= 16) fstore(slotMem(slot), r, Ty.f64); else rm(0, 0x89, true, r, slotMem(slot)); }
        statMoves++;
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
            if (d >= 16) fmovRR(d, sr); else movRR(d, sr);
            mv[k].d = NOREG; progress = true;
        }
        if (!any) break;
        if (!progress)
        {   // a cycle: free one register through the scratch register
            foreach (k; 0 .. n)
            {
                if (mv[k].d == NOREG || srcReg(mv[k].s) == NOREG) continue;
                const sr = srcReg(mv[k].s);
                const tmp = sr >= 16 ? 31 : RAX;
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
        if (d >= 16) { const r = fp(s, d); fmovRR(d, r); }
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

__gshared ulong statRotated;
/// The block emits no code but its (fused) compare and branch
bool testOnly(uint b)
{
    foreach (p; bStart[b] .. bEnd[b])
    {
        auto i = &ins[order[p]];
        if (i.op == Op.phi || i.op == Op.konst) continue;
        if ((i.fl & Ffused) && (i.op == Op.cmp)) continue;
        return false;
    }
    return true;
}
/// An empty block that only jumps on, with nothing to move on the way, is skipped
bool isTrampoline(uint b) { return bStart[b] == bEnd[b] && B[b].term == Term.jmp && B[b].s0 != b && !hasPhiMoves(b, B[b].s0); }
uint thread(uint b) { uint n = 0; while (isTrampoline(b) && n++ < 64) b = B[b].s0; return b; }
void jmpTo(uint blk) { b8(0xE9); fixups.push(Fix(code.n, thread(blk))); b32(0); }
void jccTo(uint cc, uint blk) { b8(0x0F); b8(0x80 | cc); fixups.push(Fix(code.n, thread(blk))); b32(0); }

void emitCallArgs(uint first, uint count)
{
    const m0 = moves.n;
    uint ni = 0, nf = 0, nstack = 0;
    foreach (k; 0 .. count)
    {
        const a = args[first + k];
        if (isFloat(ins[a].ty)) { if (nf < 8) moves.push(Move(16 + nf++, a)); else nstack++; }
        else if (ni < 6) moves.push(Move(argRegs[ni++], a));
        else { rm(0, 0x89, true, gp(a, RAX), Mem(RSP, NOREG, 0, cast(int)(8 * nstack++))); }
    }
    parallelMoves(m0);
}

void epilogue()
{
    if (frameSize) { if (frameSize < 128) { b8(0x48); b8(0x83); b8(0xC4); b8(frameSize); } else { b8(0x48); b8(0x81); b8(0xC4); b32(frameSize); } }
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
    case Op.shl: case Op.shr: case Op.sar: case Op.rol:
    {
        const e = i.op == Op.shl ? 4 : i.op == Op.shr ? 5 : i.op == Op.rol ? 0 : 7;
        const d = dst(v);
        if (isConst(i.b)) { movRR(d, gp(i.a, RAX), w); rr(0, 0xC1, w, e, d); b8(cast(uint)constVal(i.b)); finish(v, d); return; }
        const b = gp(i.b, RCX); movRR(RCX, b, false);
        movRR(d, gp(i.a, RAX), w); rr(0, 0xD3, w, e, d);
        finish(v, d); return;
    }
    case Op.neg: case Op.not_:
    {
        const d = dst(v); movRR(d, gp(i.a, RAX), w); rr(0, 0xF7, w, i.op == Op.neg ? 3 : 2, d); finish(v, d); return;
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
        emitCmp(v);
        const cc = i.op == Op.fcmp ? fccTab[i.c] : ccTab[i.c];
        b8(0x0F); b8(0x90 | cc); b8(0xC0);              // setcc al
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
        if (memOp(i.b))
        {
            const a = fp(i.a, 30);
            fmovRR(d, a); rm(pfx, 0x0F00 | opc[i.op - Op.fadd], false, d - 16, loadMem(i.b));
            finish(v, d); return;
        }
        const a = fp(i.a, 30), b = fp(i.b, 31);
        if (d == b && d != a)
        {
            if (i.op == Op.fadd || i.op == Op.fmul) rr(pfx, 0x0F00 | opc[i.op - Op.fadd], false, d - 16, a - 16);
            else { fmovRR(30, a); rr(pfx, 0x0F00 | opc[i.op - Op.fadd], false, 30 - 16, b - 16); fmovRR(d, 30); }
        }
        else { fmovRR(d, a); rr(pfx, 0x0F00 | opc[i.op - Op.fadd], false, d - 16, b - 16); }
        finish(v, d); return;
    }
    case Op.fneg:
    {
        const d = dst(v); const a = fp(i.a, 31);
        rr(0, 0x0F57, false, 14, 14);                   // xorps xmm14, xmm14
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F5C, false, 14, a - 16);
        fmovRR(d, 30); finish(v, d); return;
    }
    case Op.funary:
    {
        const d = dst(v); const a = fp(i.a, 31);
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F51, false, d - 16, a - 16);
        finish(v, d); return;
    }
    case Op.cvt:
    {
        const d = dst(v);
        const srcFloat = (i.b >> 8) & 1; const srcSz = i.b & 0xFF;
        if (srcFloat && isFloat(ty)) { const a = fp(i.a, 31); rr(srcSz == 4 ? 0xF3 : 0xF2, 0x0F5A, false, d - 16, a - 16); }
        else if (isFloat(ty)) { const a = gp(i.a, RAX); rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F2A, srcSz == 8, d - 16, a); }
        else { const a = fp(i.a, 31); rr(srcSz == 4 ? 0xF3 : 0xF2, 0x0F2C, w, d, a - 16); }
        finish(v, d); return;
    }
    case Op.load:
    {
        const d = dst(v);
        const m = addrMem(i.a, cast(int)i.c);
        if (isFloat(ty)) fload(d, m, ty);
        else if (ty == Ty.i8) rm(0, 0x0FB6, false, d, m);
        else if (ty == Ty.i16) rm(0, 0x0FB7, false, d, m);
        else rm(0, 0x8B, w, d, m);
        finish(v, d); return;
    }
    case Op.store:
    {
        const val = i.b;
        if (isFloat(ty)) { const s = fp(val, 31); fstore(addrMem(i.a, cast(int)i.c), s, ty); return; }
        if (isConst(val) && sconstVal(val) == cast(int)sconstVal(val))
        {
            const m = addrMem(i.a, cast(int)i.c);
            const c = cast(uint)sconstVal(val);
            if (ty == Ty.i8) { rm(0, 0xC6, false, 0, m); b8(c); }
            else if (ty == Ty.i16) { rm(0x66, 0xC7, false, 0, m); b8(c); b8(c >> 8); }
            else { rm(0, 0xC7, w, 0, m); b32(c); }
            return;
        }
        const s = gp(val, RAX);
        const m = addrMem(i.a, cast(int)i.c);
        if (ty == Ty.i8) rm(0, 0x88, false, s, m, true);
        else if (ty == Ty.i16) rm(0x66, 0x89, false, s, m);
        else rm(0, 0x89, w, s, m);
        return;
    }
    case Op.call:
    {
        if (i.c == none)
        {
            movRR(R11, gp(args[i.a], R11));
            emitCallArgs(i.a + 1, i.b - 1);
            b8(0x41); b8(0xFF); b8(0xD3);               // call r11
        }
        else
        {
            emitCallArgs(i.a, i.b);
            b8(0xE8); relocs.push(Reloc(code.n, i.c, 0)); b32(0);
        }
        goto Lresult;
    }
    case Op.opaque:
        emitCallArgs(i.a, i.b);
        b8(0xE8); relocs.push(Reloc(code.n, i.c, 2)); b32(0);
        goto Lresult;
    Lresult:
        if (ty != Ty.none && (i.fl & Flive))
        {
            if (isFloat(ty)) { if (regOf[v] != NOREG) fmovRR(regOf[v], 16); else fstore(slotMem(slotOf[v]), 16, ty); }
            else if (regOf[v] != NOREG) movRR(regOf[v], RAX); else if (slotOf[v] >= 0) rm(0, 0x89, true, RAX, slotMem(slotOf[v]));
        }
        return;
    case Op.callhi:
        if (regOf[v] != NOREG) movRR(regOf[v], RDX); else rm(0, 0x89, true, RDX, slotMem(slotOf[v]));
        return;
    case Op.memcpy:
    {
        if (i.c > 32)
        {
            const m0 = moves.n;
            moves.push(Move(RDI, i.a)); moves.push(Move(RSI, i.b));
            parallelMoves(m0);
            movImm(RDX, i.c, Ty.i64);
            b8(0xE8); relocs.push(Reloc(code.n, 0, 2)); b32(0);
            return;
        }
        const s = gp(i.b, RCX), d = gp(i.a, RDX);
        uint o = 0;
        for (; o + 8 <= i.c; o += 8) { rm(0, 0x8B, true, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x89, true, RAX, Mem(cast(ubyte)d, NOREG, 0, o)); }
        for (; o + 4 <= i.c; o += 4) { rm(0, 0x8B, false, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x89, false, RAX, Mem(cast(ubyte)d, NOREG, 0, o)); }
        for (; o < i.c; o++) { rm(0, 0x0FB6, false, RAX, Mem(cast(ubyte)s, NOREG, 0, o)); rm(0, 0x88, false, RAX, Mem(cast(ubyte)d, NOREG, 0, o), true); }
        return;
    }
    default: assert(0);
    }
}

/// Emit the machine code of the current function; returns its offset in `code`
uint emit()
{
    // frame: outgoing stack arguments, locals that live in memory, spill slots
    uint off = 0;
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        foreach (p; bStart[bi] .. bEnd[bi]) { auto i = &ins[order[p]]; if ((i.op == Op.call || i.op == Op.opaque) && i.b > 6 && (i.b - 6) * 8 > off) off = (i.b - 6) * 8; }
    }
    frameOff.setLen(F.nsym);
    foreach (s; 0 .. F.nsym)
    {
        frameOff[s] = off;
        if (symState[s] == 0) { const sz = syms[F.sym0 + s].size; const cls = syms[F.sym0 + s].sclass; if (cls != 2 && cls != 3 && cls != 6 && cls != 7) off += (sz + 7) & ~7; }
    }
    spillBase = off;
    off += nSpill * 8;
    import core.bitop : popcnt;
    const npush = popcnt(usedCallee);
    off = (off + 15) & ~15;
    if (((8 + 8 * npush + off) & 15) != 0) off += 8;
    frameSize = off;
    const start = code.n;
    if (code.n + 64 > code.cap) code.grow(code.n + 64);
    foreach (r; 0 .. 16) if ((usedCallee >> r) & 1) { if (r & 8) b8(0x41); b8(0x50 | (r & 7)); }
    if (frameSize) { if (frameSize < 128) { b8(0x48); b8(0x83); b8(0xEC); b8(frameSize); } else { b8(0x48); b8(0x81); b8(0xEC); b32(frameSize); } }
    // incoming parameters
    {
        const m0 = moves.n;
        uint ni = 0, nf = 0;
        auto eb = &B[entry];
        foreach (v; eb.first .. eb.last)
        {
            auto i = &ins[v];
            if (i.op != Op.param) continue;
            const flt = isFloat(i.ty);
            const k = i.a;
            if (!(i.fl & Flive) || (regOf[v] == NOREG && slotOf[v] < 0)) continue;
            if (flt) { if (k < 8) moves.push(Move(locOf(v), 0x8000_0000 | (16 + k))); }
            else if (k < 6) moves.push(Move(locOf(v), 0x8000_0000 | argRegs[k]));
            else
            {   // passed on the stack
                rm(0, 0x8B, true, RAX, Mem(RSP, NOREG, 0, cast(int)(frameSize + 8 * npush + 8 + 8 * (k - 6))));
                if (regOf[v] != NOREG) movRR(regOf[v], RAX); else rm(0, 0x89, true, RAX, slotMem(slotOf[v]));
            }
        }
        parallelMoves(m0);
    }
    blockLabel.setLen(B.n);
    const fix0 = fixups.n;
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        blockLabel[bi] = code.n;
        if (bi != entry && isTrampoline(bi)) continue;
        foreach (p; bStart[bi] .. bEnd[bi]) emitIns(order[p]);
        uint next = none;
        foreach (rj; ri + 1 .. rpoList.n) if (!isTrampoline(rpoList[rj])) { next = rpoList[rj]; break; }
        final switch (blk.term)
        {
            case Term.none: case Term.exit: b8(0x0F); b8(0x0B); break;      // ud2
            case Term.ret: epilogue(); break;
            case Term.retv:
            {
                const v = blk.cond;
                if (isFloat(ins[v].ty)) fmovRR(16, fp(v, 16));
                else
                {
                    if (blk.retHi != none) { const h = gp(blk.retHi, RDX); movRR(RDX, h); }
                    const r = gp(v, RAX); movRR(RAX, r);
                }
                epilogue();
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
                    const c = hb.cond;
                    emitCmp(c);
                    const cc = ccTab[ins[c].c];
                    if (thread(hb.s1) == next) jccTo(cc, hb.s0);
                    else if (thread(hb.s0) == next) jccTo(cc ^ 1, hb.s1);
                    else { jccTo(cc, hb.s0); jmpTo(hb.s1); }
                    statRotated++;
                    break;
                }
                jmpTo(blk.s0);
                break;
            }
            case Term.br:
            {
                const c = blk.cond;
                uint cc;
                if (ins[c].fl & Ffused) { emitCmp(c); cc = ins[c].op == Op.fcmp ? fccTab[ins[c].c] : ccTab[ins[c].c]; }
                else { const r = gp(c, RAX); rr(0, 0x85, false, r, r); cc = 0x5; }
                const tMoves = hasPhiMoves(bi, blk.s0);
                if (!tMoves)
                {
                    if (thread(blk.s0) == next && !hasPhiMoves(bi, blk.s1)) { jccTo(cc ^ 1, blk.s1); break; }
                    jccTo(cc, blk.s0);
                    phiMoves(bi, blk.s1);
                    if (thread(blk.s1) != next) jmpTo(blk.s1);
                }
                else
                {   // moves for the taken edge go in a stub after the fall-through path
                    b8(0x0F); b8(0x80 | cc); const at = code.n; b32(0);
                    phiMoves(bi, blk.s1);
                    jmpTo(blk.s1);
                    *cast(int*)(code.p + at) = cast(int)(code.n - (at + 4));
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
                uint[64] stubAt = void; uint nstub = 0;
                foreach (k; 0 .. ncase)
                {
                    const cv = swval[blk.s0 + 1 + k];
                    if (cv == cast(int)cv) { b8(0x48); b8(0x3D); b32(cast(uint)cv); } else { movImm(R11, cv, Ty.i64); rr(0, 0x39, true, R11, RAX); }
                    const t = swsucc[blk.s0 + 1 + k];
                    if (hasPhiMoves(bi, t) && nstub < 64) { b8(0x0F); b8(0x84); stubAt[nstub++] = code.n; b32(k); }
                    else jccTo(0x4, t);
                }
                const dflt = swsucc[blk.s0];
                phiMoves(bi, dflt);
                jmpTo(dflt);
                foreach (s; 0 .. nstub)
                {
                    const at = stubAt[s]; const k = *cast(uint*)(code.p + at);
                    *cast(int*)(code.p + at) = cast(int)(code.n - (at + 4));
                    const t = swsucc[blk.s0 + 1 + k];
                    phiMoves(bi, t);
                    jmpTo(t);
                }
                break;
            }
        }
    }
    foreach (k; fix0 .. fixups.n) { const f = fixups[k]; *cast(int*)(code.p + f.at) = cast(int)(blockLabel[f.blk] - (f.at + 4)); }
    fixups.n = fix0;
    statCodeBytes += code.n - start;
    return start;
}
