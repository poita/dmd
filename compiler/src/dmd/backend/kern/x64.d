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
import core.bitop : bsf, bsr;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.cg : tls_get_addr_sym, cseg;
import dmd.backend.code;
import dmd.backend.global;
import dmd.backend.obj;
import dmd.backend.symbol;
import dmd.backend.dout : out_readonly_sym;
import dmd.backend.ty : mTYvolatile, TYfloat, TYdouble;
import dmd.backend.x86.code_x86 : CF;
import dmd.backend.x86.cgcod : cgstate;
import dmd.backend.dwarfdbginf : dwarf_CFA_set_loc, dwarf_CFA_set_reg_offset, dwarf_CFA_offset;

import dmd.backend.kern.ssa;
import dmd.backend.kern.lower;
import dmd.backend.kern.alloc;

nothrow:

private:

enum : ubyte { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, NOREG = 0xFF }
// rax, rcx, rdx and r11 are scratch (never allocated); xmm14 and xmm15 (registers 30 and 31) are scratch
enum uint x64CallerSaved = (1 << RSI) | (1 << RDI) | (1 << R8) | (1 << R9) | (1 << R10);
enum uint x64CalleeSaved = (1 << RBX) | (1 << RBP) | (1 << R12) | (1 << R13) | (1 << R14) | (1 << R15);
enum uint xmmAlloc = 0x3FFF;
enum X13 = 29, X14 = 30, X15 = 31;      // (xmm13 is scratch only in functions with vectors)

struct Reloc { uint at; void* sym; int addend; ubyte kind; ubyte trail; }   // kind 0: call, 1: rip-relative data
/// A jump to resolve: `at` is the position of its 32 bit displacement
struct Fix { uint at; uint tgt; ubyte kind; }
enum : ubyte { FixJmp = 1, FixLocal = 2, FixJpSkip = 4, FixShort = 8, FixRip = 16 }    // jmp not jcc; tgt is a code position, not a block; follows a `jp` over it
struct SwEntry { uint table, tgt; bool local; }    // table: the first entry of its table
struct Cfa { uint at; ubyte reg; }  // after the instruction ending at `at`: reg pushed, or (NOREG) the frame allocated

__gshared
{
    Vec!Fix fixups;
    Vec!uint cutSum;         // resolveJumps: bytes cut before each jump
    Vec!Reloc relocs;
    Vec!uint toDefault;      // searchSwitch: the jumps to the default case
    Vec!SwEntry swTab;       // entries of the jump tables, which follow the code
    Vec!uint swOrder;
    Vec!Cfa cfas;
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
__gshared bool keepFlags;       // the flags are in use: constants are made without changing them
void movImm(uint d, ulong v)
{
    if (v == 0 && !keepFlags) { rr(0, 0x31, false, d, d); return; }
    if (v <= 0xFFFF_FFFF) { if (d & 8) b8(0x41); b8(0xB8 | (d & 7)); b32(cast(uint)v); return; }
    if (cast(long)v == cast(int)v) { b8(0x48 | ((d & 8) ? 1 : 0)); b8(0xC7); b8(0xC0 | (d & 7)); b32(cast(uint)v); return; }
    b8(0x48 | ((d & 8) ? 1 : 0)); b8(0xB8 | (d & 7)); b64(v);
}
__gshared bool wideFp;          // the function has 128-bit vectors: frame slots are 16 bytes
Mem slotMem(int slot) { return Mem(RSP, NOREG, 0, cast(int)(spillBase + slot * (wideFp ? 16 : 8))); }
void fmovRR(uint d, uint s) { if (d != s) rr(0, 0x0F28, false, d - 16, s - 16); }
uint fpfx(ubyte ty) { return ty == Ty.f32 ? 0xF3 : isVec(ty) ? 0 : 0xF2; }      // movss, movups, movsd
void fload(uint d, Mem m, ubyte ty) { rm(fpfx(ty), 0x0F10, false, d - 16, m); }
void fstore(Mem m, uint s, ubyte ty) { rm(fpfx(ty), 0x0F11, false, s - 16, m); }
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
/// d = a * c without a multiplication, in up to two steps (or three of which one is a move)
private bool mulBySmall(uint d, uint a, int c, bool w)
{
    void lea(uint x, int m) { rm(0, 0x8D, w, d, Mem(cast(ubyte)x, cast(ubyte)x, cast(ubyte)(m == 3 ? 1 : m == 5 ? 2 : 3), 0)); }
    static bool isLea(int m) { return m == 3 || m == 5 || m == 9; }
    if (c < 3) return false;
    if (isLea(c)) { lea(a, c); return true; }
    foreach (m; [9, 5, 3])
    {
        if (c % m) continue;
        const r = c / m;
        if (isLea(r)) { lea(a, m); lea(d, r); return true; }
        if (!(r & (r - 1))) { lea(a, m); rr(0, 0xC1, w, 4, d); b8(ctz(r)); return true; }
    }
    const up = !(c & (c + 1));
    if (!up && ((c - 1) & (c - 2))) return false;
    const t = d == a ? RAX : d;
    if (t == a) return false;
    movRR(t, a, w);
    rr(0, 0xC1, w, 4, t); b8(ctz(up ? c + 1 : c - 1));
    rr(0, up ? 0x29 : 0x01, w, a, t);
    movRR(d, t, w);
    return true;
}

private uint ctz(uint x) { uint n = 0; while (!(x & 1)) { x >>= 1; n++; } return n; }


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
            rr(0, 0xC1, i.ty == Ty.i64, 4, scratch); b8(cast(uint)constVal(i.b));
            return scratch;
        }
        rm(0, 0x8D, true, scratch, addrMem(v, 0, scratch));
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
        fload(scratch, constMem(v), i.ty); return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    fload(scratch, slotMem(slotOf[v]), i.ty);
    return scratch;
}
/// A value in a register with a home slot is stored there where it is made, and those needed
/// after a call are loaded again after it
void storeHome(uint v)
{
    const r = regOf[v];
    if (r >= 16) fstore(slotMem(homeOf[v]), r, isVec(ins[v].ty) ? Ty.v4 : Ty.f64);
    else rm(0, 0x89, true, r, slotMem(homeOf[v]));
}
void afterIns(uint v, uint p)
{
    if (homeOf[v] >= 0 && regOf[v] != NOREG && ins[v].op != Op.param) storeHome(v);
    const op = ins[v].op;
    if (op != Op.call && op != Op.tlsaddr) return;
    foreach (k; 0 .. reloadVals.n)
    {
        const w = reloadVals[k];
        if (regOf[w] == NOREG || pos[w] >= p || p >= iend[w]) continue;
        const r = regOf[w];
        if (r >= 16) fload(r, slotMem(homeOf[w]), isVec(ins[w].ty) ? Ty.v4 : Ty.f64);
        else rm(0, 0x8B, true, r, slotMem(homeOf[w]));
    }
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

/// The memory operand for address `base` + off. What of it is not in a register is loaded into tmp.
Mem addrMem(uint base, int off, uint tmp = R11)
{
    static bool inReg(uint v) { return !isVirtual(ins[v].op) && !(ins[v].fl & Ffused) && regOf[v] != NOREG; }
    auto i = &ins[base];
    if (i.op == Op.frameaddr) return frameMem(i.c, cast(int)i.a + off);
    if (i.op == Op.globaddr) return Mem(NOREG, NOREG, 0, cast(int)i.a + off, symOf(*i));
    if (i.op == Op.add && (i.fl & Ffused))
    {
        Mem m; m.disp = off;
        if (ins[i.a].op == Op.frameaddr) { m = frameMem(ins[i.a].c, cast(int)ins[i.a].a + off); assert(m.base == RSP); }
        else m.base = NOREG;
        auto j = &ins[i.b];
        uint x = i.b;
        if (j.op == Op.shl && (j.fl & Ffused)) { x = j.a; m.scale = cast(ubyte)constVal(j.b); }
        if (m.base == NOREG)
        {
            if (!inReg(i.a) && !inReg(x))
            {   // both have to be loaded, into the one register: their sum
                const ab = !isVirtual(ins[i.a].op) && !(ins[i.a].fl & Ffused);
                const first = ab ? x : i.a, y = ab ? i.a : x;
                movRR(tmp, gp(first, tmp));
                if (ab && m.scale) { rr(0, 0xC1, true, 4, tmp); b8(m.scale); }
                assert(!isVirtual(ins[y].op) && !(ins[y].fl & Ffused));
                foreach (k; 0 .. ab ? 1 : 1 << m.scale) rm(0, 0x03, true, tmp, slotMem(slotOf[y]));
                return Mem(cast(ubyte)tmp, NOREG, 0, off);
            }
            m.base = cast(ubyte)gp(i.a, tmp);
        }
        m.index = cast(ubyte)gp(x, tmp);
        if (m.index == RSP) assert(0);
        return m;
    }
    return Mem(cast(ubyte)gp(base, tmp), NOREG, 0, off);
}

/// Can v be the memory operand of the instruction using it: a load made part of it, or a floating point constant?
bool memOp(uint v) { return (ins[v].op == Op.load && (ins[v].fl & Ffused)) || (ins[v].op == Op.konst && isFloat(ins[v].ty) && constVal(v) != 0); }
Mem loadMem(uint v) { return ins[v].op == Op.konst ? constMem(v) : addrMem(ins[v].a, cast(int)ins[v].c); }
/// A floating point constant in memory
Mem constMem(uint v)
{
    ulong x = constVal(v);
    return Mem(NOREG, NOREG, 0, 0, ins[v].ty == Ty.f32 ? out_readonly_sym(TYfloat, (cast(void*)&x)[0 .. 4]) : out_readonly_sym(TYdouble, (cast(void*)&x)[0 .. 8]));
}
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
        const a = fp(swap ? i.b : i.a, X14), y = swap ? i.a : i.b;
        if (ins[y].op == Op.konst && constVal(y)) rm(i.ty == Ty.f64 ? 0x66 : 0, 0x0F2E, false, a - 16, constMem(y));
        else rr(i.ty == Ty.f64 ? 0x66 : 0, 0x0F2E, false, a - 16, fp(y, X15) - 16);       // ucomis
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
    if (flagsOf == i.a && flagsAt == code.n && ins[i.a].ty == i.ty && isConst(i.b) && constVal(i.b) == 0)
    {   // compared with 0 right after it was made
        if (i.c == Cond.eq || i.c == Cond.ne) return jc;
        if (i.c == Cond.lt) return JC(0, 0x8);
        if (i.c == Cond.ge) return JC(0, 0x9);
    }
    if (memOp(i.a))
    {   // cmp [mem], imm or reg
        auto m = loadMem(i.a);
        if (isConst(i.b) && sconstVal(i.b, i.ty) == cast(int)sconstVal(i.b, i.ty))
        {
            const c = cast(int)sconstVal(i.b, i.ty);
            if (c >= -128 && c <= 127) rmImm(0, 0x83, w, 7, m, c, 1); else rmImm(0, 0x81, w, 7, m, c, 4);
            return jc;
        }
        rm(0, 0x39, w, gp(i.b, RAX), m);
        return jc;
    }
    if (ins[i.a].op == Op.and && (ins[i.a].fl & Ffused))
    {   // (x & y) compared with 0
        auto n = &ins[i.a];
        const x = gp(n.a, RAX);
        if (isConst(n.b))
        {
            const y = i.ty == Ty.i64 ? constVal(n.b) : cast(uint)constVal(n.b);
            if (y <= 0x7F) { rr(0, 0xF6, false, 0, x, true); b8(cast(uint)y); return jc; }          // test r8, imm8 (the sign bit is not looked at)
            if (y <= 0x7FFF_FFFF || (!w && y <= 0xFFFF_FFFF)) { rr(0, 0xF7, false, 0, x); b32(cast(uint)y); return jc; }
        }
        rr(0, 0x85, w, gp(n.b, R11), x);
        return jc;
    }
    if (memOp(i.b)) { const a = gp(i.a, RAX); rm(0, 0x3B, w, a, loadMem(i.b)); return jc; }
    const a = gp(i.a, RAX);
    const pfx = i.ty == Ty.i16 ? 0x66 : 0;
    if (isConst(i.b))
    {
        const c = sconstVal(i.b, i.ty);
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

__gshared Vec!uint lpStubs;     // landing pads with moves: handler, offset, length of the moves

/// The scratch register of parallelMoves(): rax, but r11 where rax and rdx hold values (at landing pads)
__gshared ubyte mvTmp = RAX;

/// Emit a set of moves that conceptually happen at once
void parallelMoves(uint first)
{
    const n = moves.n - first;
    auto mv = moves.p + first;
    // Where a source is: a register, 0x100 + frame slot, or NOREG for a value that is made on the spot
    uint srcLoc(uint s)
    {
        if (s & 0x8000_0000) return s & 0xFF;
        if (isVirtual(ins[s].op)) return NOREG;
        if (regOf[s] != NOREG) return regOf[s];
        if ((ins[s].fl & Ffused) || slotOf[s] < 0) return NOREG;
        return 0x100 + slotOf[s];
    }
    bool isRead(uint k)
    {
        const d = mv[k].d;
        foreach (j; 0 .. n) if (j != k && mv[j].d != NOREG && srcLoc(mv[j].s) == d) return true;
        return false;
    }
    void stReg(uint r, int slot, ubyte fty) { if (r >= 16) fstore(slotMem(slot), r, fty); else rm(0, 0x89, true, r, slotMem(slot)); }
    void ldReg(uint r, int slot, ubyte fty) { if (r >= 16) fload(r, slotMem(slot), fty); else rm(0, 0x8B, true, r, slotMem(slot)); }
    void made(uint k)
    {   // a constant or an address
        const d = mv[k].d; const s = mv[k].s;
        const sflt = isFloatVal(s);
        if (d >= 0x100)
        {
            if (sflt) stReg(fp(s, X15), d - 0x100, ins[s].ty); else stReg(gp(s, mvTmp), d - 0x100, Ty.f64);
        }
        else if (d >= 16)
        {
            if (sflt) { const r = fp(s, d); fmovRR(d, r); }
            else fFromGp(d, gp(s, mvTmp), Ty.f64);
        }
        else if (sflt) gpFromF(d, fp(s, X15));
        else { const r = gp(s, d); movRR(d, r); }
        mv[k].d = NOREG;
    }
    // 1. constants and addresses into frame slots that no move reads
    foreach (k; 0 .. n)
        if (mv[k].d >= 0x100 && mv[k].d != NOREG && srcLoc(mv[k].s) == NOREG && !isRead(k)) made(k);
    // 2. moves between registers and frame slots; a move waits until its destination is no longer read
    for (;;)
    {
        bool any = false, progress = false;
        foreach (k; 0 .. n)
        {
            const d = mv[k].d;
            if (d == NOREG) continue;
            const s = mv[k].s;
            const sl = srcLoc(s);
            if (sl == NOREG) continue;                  // made in step 3
            if (sl == d) { mv[k].d = NOREG; continue; }
            any = true;
            if (isRead(k)) continue;
            const ubyte fty = (s & 0x8000_0000) || !isFloatVal(s) ? (wideFp && sl < 0x100 && sl >= 16 ? Ty.v4 : Ty.f64) : ins[s].ty;
            if (d >= 0x100)
            {
                if (sl < 0x100) stReg(sl, d - 0x100, fty);
                else
                {   // slot to slot through the scratch register that holds nothing
                    bool busy = false;
                    foreach (j; 0 .. n) if (mv[j].d != NOREG && mv[j].s == (0x8000_0000 | mvTmp)) { busy = true; break; }
                    const t = busy ? X15 : mvTmp;
                    if (isVec(fty)) { ldReg(X14, sl - 0x100, fty); stReg(X14, d - 0x100, fty); }
                    else { ldReg(t, sl - 0x100, Ty.f64); stReg(t, d - 0x100, Ty.f64); }
                }
            }
            else if (sl >= 0x100) ldReg(d, sl - 0x100, fty);
            else if (d >= 16) { if (sl >= 16) fmovRR(d, sl); else fFromGp(d, sl, Ty.f64); }
            else if (sl >= 16) gpFromF(d, sl);
            else movRR(d, sl);
            mv[k].d = NOREG; progress = true;
        }
        if (!any) break;
        if (!progress)
        {   // a cycle: free one location through a scratch register
            foreach (k; 0 .. n)
            {
                if (mv[k].d == NOREG) continue;
                const sl = srcLoc(mv[k].s);
                if (sl == NOREG) continue;
                const vecSlot = sl >= 0x100 && !(mv[k].s & 0x8000_0000) && isVec(ins[mv[k].s].ty);
                const tmp = (sl < 0x100 && sl >= 16) || vecSlot ? X15 : mvTmp;
                if (sl >= 0x100) ldReg(tmp, sl - 0x100, vecSlot ? Ty.v4 : Ty.f64);
                else if (sl >= 16) fmovRR(tmp, sl);
                else movRR(tmp, sl);
                foreach (j; 0 .. n) if (mv[j].d != NOREG && srcLoc(mv[j].s) == sl) mv[j].s = 0x8000_0000 | tmp;
                break;
            }
        }
    }
    // 3. the remaining constants and addresses
    foreach (k; 0 .. n)
        if (mv[k].d != NOREG) made(k);
    moves.n = first;
}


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

/// The entries of the jump tables: the distances of the targets from the table
void writeTables(scope uint delegate(uint) nothrow adj)
{
    if (!swTab.n) return;
    const at0 = code.n - swTab.n * 4;
    foreach (k; 0 .. swTab.n)
    {
        const e = swTab[k];
        *cast(int*)(code.p + at0 + k * 4) = cast(int)(adj(e.local ? e.tgt : blockLabel[e.tgt]) - (at0 + e.table * 4));
    }
}

/// Resolve the jumps, in their short forms where the targets are near
void resolveJumps()
{
    // room for the jump tables
    if (code.n + swTab.n * 4 + 8 > code.cap) code.grow(code.n + swTab.n * 4 + 8);
    const tables = code.n;
    code.n += swTab.n * 4;
    const n = fixups.n;
    if (!n) return;
    foreach (ref f; fixups[]) if (f.kind & FixRip) f.tgt = tables + f.tgt * 4;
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
        if (f.kind & FixRip) continue;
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
        writeTables((uint x) => x);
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
    foreach (ref l; lineRecs[]) l.at = adj(l.at);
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
    writeTables(&adj);
}

/// The switch that ends block bi as a jump through a table
void jumpTable(uint bi, uint next)
{
    auto blk = &B[bi];
    const ncase = blk.s1 - 1;
    const lo = swRuns[0].lo;
    const ulong range = cast(ulong)(swRuns[swRuns.n - 1].hi - lo) + 1;
    const dflt = swsucc[blk.s0];
    const r = gp(blk.cond, RAX);
    uint idx = r;
    if (lo)
    {
        idx = RAX;
        if (-lo == cast(int)-lo) rm(0, 0x8D, true, RAX, Mem(cast(ubyte)r, NOREG, 0, cast(int)-lo));
        else { movImm(R11, cast(ulong)-lo); movRR(RAX, r); rr(0, 0x01, true, R11, RAX); }
    }
    if (range <= 128) { rr(0, 0x83, true, 7, idx); b8(cast(uint)(range - 1)); } else { rr(0, 0x81, true, 7, idx); b32(cast(uint)(range - 1)); }
    b8(0x0F); b8(0x87);                                 // ja default
    const toDflt = fixups.push(Fix(code.n, thread(dflt), 0)); b32(0);
    b8(0x4C); b8(0x8D); b8(0x1D); fixups.push(Fix(code.n, swTab.n, FixRip | FixLocal)); b32(0);     // lea r11, [rip + table]
    b8(0x49); if (idx & 8) { code[code.n - 1] = 0x4B; }
    b8(0x63); b8(0x04); b8(0x80 | ((idx & 7) << 3) | 3);    // movsxd rax, dword ptr [r11 + idx * 4]
    rr(0, 0x01, true, R11, RAX);                        // add rax, r11
    b8(0xFF); b8(0xE0);                                 // jmp rax
    const table = swTab.n;
    foreach (k; 0 .. cast(uint)range) swTab.push(SwEntry(table, dflt, false));
    foreach (k; 1 .. ncase + 1) swTab[table + cast(uint)(swval[blk.s0 + k] - lo)].tgt = swsucc[blk.s0 + k];
    // the edges with moves go through stubs, one for each target
    foreach (k; table .. swTab.n)
    {
        if (swTab[k].local) continue;
        const t = swTab[k].tgt;
        if (!hasPhiMoves(bi, t)) { swTab[k].tgt = thread(t); swTab[k].local = false; continue; }
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        const at = code.n;
        foreach (j; k .. swTab.n) if (!swTab[j].local && swTab[j].tgt == t) { swTab[j].tgt = at; swTab[j].local = true; }
        if (t == dflt) { fixups[toDflt].tgt = at; fixups[toDflt].kind = FixLocal; }
        phiMoves(bi, t);
        jmpTo(t);
    }
    if (!(fixups[toDflt].kind & FixLocal) && hasPhiMoves(bi, dflt))
    {
        fixups[toDflt].tgt = code.n; fixups[toDflt].kind = FixLocal;
        phiMoves(bi, dflt);
        jmpTo(dflt);
    }
}

/* The switch that ends block bi as a binary search that ends in short chains of compares. Edges
 * with phi moves go through stubs.
 */
void searchSwitch(uint bi, uint next)
{
    auto blk = &B[bi];
    const r = gp(blk.cond, RAX);
    const dflt = swsucc[blk.s0];
    const dfltMoves = hasPhiMoves(bi, dflt);
    toDefault.n = 0;
    bool inverted = false;      // the last chain ends in the block that comes next
    bool flagsSet = false;      // the flags still hold the comparison with flagsVal
    long flagsVal;
    void compare(uint reg, long cv)
    {
        if (!cv) rr(0, 0x85, true, reg, reg);
        else if (cv == cast(byte)cv) { rr(0, 0x83, true, 7, reg); b8(cast(uint)cv); }
        else if (cv == cast(int)cv) { rr(0, 0x81, true, 7, reg); b32(cast(uint)cv); }
        else { movImm(R11, cv); rr(0, 0x39, true, R11, reg); }
    }
    uint jcc(uint cc, uint tgt, ubyte kind)
    {
        b8(0x0F); b8(0x80 | cc);
        const fx = fixups.push(Fix(code.n, tgt, kind)); b32(0);
        return fx;
    }
    /// jump to tgt if the value is in the run, or is not
    uint test(ref SwRun s, bool inside, uint tgt, ubyte kind)
    {
        if (s.lo == s.hi)
        {
            if (!flagsSet || s.lo != flagsVal) compare(r, s.lo);
            return jcc(inside ? 4 : 5, tgt, kind);
        }
        uint x = r;
        if (s.lo)
        {
            x = R11;
            if (-s.lo == cast(int)-s.lo) rm(0, 0x8D, true, R11, Mem(cast(ubyte)r, NOREG, 0, cast(int)-s.lo));
            else { movImm(R11, -s.lo); rr(0, 0x01, true, r, R11); }
        }
        compare(x, s.hi - s.lo);
        return jcc(inside ? 6 : 7, tgt, kind);
    }
    void search(uint lo, uint hi, bool last)
    {
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        if (hi - lo <= 3)
        {
            uint kn = none;     // the run whose code comes next
            if (last && !dfltMoves)
                foreach (k; lo .. hi) if (!swRuns[k].moves && swRuns[k].tgt == next) { kn = k; break; }
            foreach (k; lo .. hi)
            {
                if (k == kn) continue;
                if (swRuns[k].moves)
                {
                    const fx = test(swRuns[k], false, none, FixLocal);
                    phiMoves(bi, swRuns[k].tgt);
                    jmpTo(swRuns[k].tgt);
                    fixups[fx].tgt = code.n;
                }
                else test(swRuns[k], true, swRuns[k].tgt, 0);
                flagsSet = false;
            }
            if (kn != none) { test(swRuns[kn], false, thread(dflt), 0); inverted = true; }
            else if (!last) { b8(0xE9); toDefault.push(fixups.push(Fix(code.n, none, FixJmp | FixLocal))); b32(0); }
            return;
        }
        const mid = (lo + hi) / 2;
        compare(r, swRuns[mid].lo);
        const fx = jcc(0xC, none, FixLocal);        // jl
        flagsSet = true; flagsVal = swRuns[mid].lo;
        search(mid, hi, false);
        flagsSet = false;
        fixups[fx].tgt = code.n;
        search(lo, mid, last);
    }
    search(0, swRuns.n, true);
    foreach (f; toDefault[])
    {
        if (dfltMoves) fixups[f].tgt = code.n;
        else { fixups[f].tgt = thread(dflt); fixups[f].kind = FixJmp; }
    }
    if (inverted) return;
    phiMoves(bi, dflt);
    if (thread(dflt) != next) jmpTo(dflt);
}

void addSp(uint n, bool sub)
{
    if (!n) return;
    if (n < 128) { b8(0x48); b8(0x83); b8(sub ? 0xEC : 0xC4); b8(n); } else { b8(0x48); b8(0x81); b8(sub ? 0xEC : 0xC4); b32(n); }
}

void epilogue()
{
    addSp(frameSize, false);
    for (uint m = usedCallee & 0xFFFF; m; m &= ~(1u << bsr(m)))
    {
        const r = bsr(m);
        if (r & 8) b8(0x41); b8(0x58 | (r & 7));
    }
    b8(0xC3);
}

/// An instruction on 128-bit vectors (see vec.d), with SSE2. Nothing says the addresses are aligned.
void emitVec(uint v)
{
    auto i = &ins[v];
    const two = i.ty == Ty.v2;          // lanes of 64 bits
    // 0F opc /r on xmm registers
    void op2(uint pfx, uint opc, uint d, uint s) { rr(pfx, 0x0F00 | opc, false, d - 16, s - 16); }
    void splat(uint d, uint s) { op2(0x66, 0x70, d, s); b8(two ? 0x44 : 0); }        // pshufd
    void shift(uint opc, uint sub, uint d, uint n) { op2(0x66, opc, 16 + sub, d); b8(n); }
    /// d = a op b
    void two2(uint pfx, uint opc, bool commut)
    {
        const d = dst(v);
        const a = fp(i.a, X14), b = fp(i.b, X15);
        if (d == b && d != a)
        {
            if (commut) op2(pfx, opc, d, a);
            else { fmovRR(X14, a); op2(pfx, opc, X14, b); fmovRR(d, X14); }
        }
        else { fmovRR(d, a); op2(pfx, opc, d, b); }
        finish(v, d);
    }
    const uint pd = two ? 0x66 : 0;
    switch (i.op)
    {
    case Op.load:
    {
        const d = dst(v);
        fload(d, addrMem(i.a, cast(int)i.c), Ty.v4);
        finish(v, d); return;
    }
    case Op.store:
    {
        const s = fp(i.b, X15);
        fstore(addrMem(i.a, cast(int)i.c), s, Ty.v4);
        return;
    }
    case Op.fadd: two2(pd, 0x58, true); return;
    case Op.fsub: two2(pd, 0x5C, false); return;
    case Op.fmul: two2(pd, 0x59, true); return;
    case Op.fdiv: two2(pd, 0x5E, false); return;
    case Op.add: two2(0x66, two ? 0xD4 : 0xFE, true); return;
    case Op.sub: two2(0x66, two ? 0xFB : 0xFA, false); return;
    case Op.and: two2(0x66, 0xDB, true); return;
    case Op.or: two2(0x66, 0xEB, true); return;
    case Op.xor: two2(0x66, 0xEF, true); return;
    case Op.mul:
    {   // the even and the odd lanes apart: pmuludq gives products of 64 bits
        const a = fp(i.a, X14), b = fp(i.b, X15);
        op2(0x66, 0x70, X13, a); b8(0xF5);
        fmovRR(X14, a);
        op2(0x66, 0xF4, X14, b);
        op2(0x66, 0x70, X15, b); b8(0xF5);
        op2(0x66, 0xF4, X13, X15);
        op2(0x66, 0x70, X14, X14); b8(0xE8);
        op2(0x66, 0x70, X13, X13); b8(0xE8);
        op2(0x66, 0x62, X14, X13);                  // punpckldq
        const d = dst(v);
        fmovRR(d, X14);
        finish(v, d); return;
    }
    case Op.shl: case Op.shr: case Op.sar:
    {
        const d = dst(v);
        fmovRR(d, fp(i.a, d));
        shift(two ? 0x73 : 0x72, i.op == Op.shl ? 6 : i.op == Op.shr ? 2 : 4, d, i.c);
        finish(v, d); return;
    }
    case Op.neg:
    {
        const a = fp(i.a, X14);
        op2(0x66, 0xEF, X15, X15);
        op2(0x66, two ? 0xFB : 0xFA, X15, a);
        const d = dst(v);
        fmovRR(d, X15);
        finish(v, d); return;
    }
    case Op.not_:
    {
        const d = dst(v);
        fmovRR(d, fp(i.a, d));
        op2(0x66, 0x76, X15, X15);
        op2(0x66, 0xEF, d, X15);
        finish(v, d); return;
    }
    case Op.sext: case Op.zext:
    {
        const a = fp(i.a, X14);
        if (i.op == Op.zext) op2(0x66, 0xEF, X15, X15); else { fmovRR(X15, a); shift(0x72, 4, X15, 31); }
        const d = dst(v);
        fmovRR(d, a);
        op2(0x66, 0x62, d, X15);                    // punpckldq
        finish(v, d); return;
    }
    case Op.vcmp:
    {
        const c = cast(Cond)i.c;
        const swap = c == Cond.lt || c == Cond.ge;
        const a = fp(swap ? i.b : i.a, X14), b = fp(swap ? i.a : i.b, X15);
        fmovRR(X14, a);
        op2(0x66, c <= Cond.ne ? 0x76 : 0x66, X14, b);          // pcmpeqd, pcmpgtd
        if (c == Cond.ne || c == Cond.le || c == Cond.ge) { op2(0x66, 0x76, X15, X15); op2(0x66, 0xEF, X14, X15); }
        const d = dst(v);
        fmovRR(d, X14);
        finish(v, d); return;
    }
    case Op.vfcmp:
    {
        const c = cast(Cond)(i.c & 15);
        const swap = c == Cond.gt || c == Cond.ge;
        const a = fp(swap ? i.b : i.a, X14), b = fp(swap ? i.a : i.b, X15);
        fmovRR(X14, a);
        uint k = c == Cond.eq ? 0 : c == Cond.ne ? 4 : c == Cond.lt || c == Cond.gt ? 1 : 2;
        if (i.c & condNeg) k ^= 4;
        op2(pd, 0xC2, X14, b); b8(k);
        const d = dst(v);
        fmovRR(d, X14);
        finish(v, d); return;
    }
    case Op.sel:
    {   // b ^ ((a ^ b) & mask)
        fmovRR(X15, fp(i.a, X15));
        op2(0x66, 0xEF, X15, fp(i.b, X14));
        op2(0x66, 0xDB, X15, fp(i.c, X14));
        op2(0x66, 0xEF, X15, fp(i.b, X14));
        const d = dst(v);
        fmovRR(d, X15);
        finish(v, d); return;
    }
    case Op.fneg: case Op.fabs:
    {
        const d = dst(v); const a = fp(i.a, X14);
        op2(0x66, 0x76, X15, X15);                                      // pcmpeqd: all ones
        if (i.op == Op.fneg) shift(two ? 0x73 : 0x72, 6, X15, two ? 63 : 31); else shift(two ? 0x73 : 0x72, 2, X15, 1);   // the signs; all but the signs
        fmovRR(d, a);
        op2(0, i.op == Op.fneg ? 0x57 : 0x54, d, X15);                  // xorps, andps
        finish(v, d); return;
    }
    case Op.fsqrt: case Op.i2f: case Op.cvtff:
    {
        const d = dst(v); const a = fp(i.a, X14);
        if (i.op == Op.fsqrt) op2(pd, 0x51, d, a);
        else if (i.op == Op.cvtff) op2(two ? 0 : 0x66, 0x5A, d, a);     // cvtps2pd, cvtpd2ps
        else if (two) op2(0xF3, 0xE6, d, a);                            // cvtdq2pd
        else op2(0, 0x5B, d, a);                                        // cvtdq2ps
        finish(v, d); return;
    }
    case Op.f2i:
    {
        const d = dst(v);
        if (!(i.c & 1)) { op2(0x66, 0xE6, d, fp(i.a, X14)); finish(v, d); return; }     // cvttpd2dq
        if (!(i.c & 2)) { op2(0xF3, 0x5B, d, fp(i.a, X14)); finish(v, d); return; }     // cvttps2dq
        // round down: where the truncated value is above, add the -1 the comparison gives (not for a NaN)
        const a = fp(i.a, d);
        const kept = d != X14;
        op2(0xF3, 0x5B, X15, a);
        if (!kept) fstore(slotMem(slotOf[v]), X15, Ty.v4);              // v lives in the frame: only two registers here
        const f = kept ? X14 : X15;
        op2(0, 0x5B, f, X15);
        fmovRR(d, a);
        op2(0, 0xC2, d, f); b8(1);                                      // cmpltps d, f
        if (!kept) fload(X15, slotMem(slotOf[v]), Ty.v4);
        op2(0x66, 0xFE, d, X15);                                        // paddd
        finish(v, d); return;
    }
    case Op.vdup:
    {
        const d = dst(v);
        const x = i.a;
        if (isConst(x) && constVal(x) == 0) { op2(0, 0x57, d, d); finish(v, d); return; }
        if (isConst(x) && !isFloatVal(x))
        {
            const ulong bits = two ? constVal(x) : cast(uint)constVal(x);
            if (bits == (two ? ulong.max : uint.max)) { op2(0x66, 0x76, d, d); finish(v, d); return; }
            movImm(RAX, bits); fFromGp(d, RAX, Ty.f64); splat(d, d);
        }
        else if (isFloatVal(x)) splat(d, fp(x, X14));
        else { fFromGp(d, gp(x, RAX), Ty.f64); splat(d, d); }
        finish(v, d); return;
    }
    case Op.viota:
    {
        const d = dst(v);
        fmovRR(d, fp(i.a, d));
        movImm(RAX, two ? 1 : 0x1_0000_0000);
        fFromGp(X15, RAX, Ty.f64);
        if (two) { op2(0x66, 0x70, X15, X15); b8(0x4E); }               // the 1 in the upper lane
        else
        {
            movImm(RAX, 0x3_0000_0002); fFromGp(X13, RAX, Ty.f64);
            op2(0x66, 0x6C, X15, X13);              // punpcklqdq
        }
        op2(0x66, two ? 0xD4 : 0xFE, d, X15);
        finish(v, d); return;
    }
    default: assert(0);
    }
}

/// The flags are those of the value flagsOf, up to code offset flagsAt
private __gshared uint flagsOf = none, flagsAt;
/// and at code offset selAt they are those of selJc, for selOf: the condition of the select that ends there
private __gshared uint selOf = none, selAt;
private __gshared JC selJc;

void emitIns(uint v)
{
    const before = code.n;
    emitIns2(v);
    switch (ins[v].op)
    {
        case Op.sub: case Op.and: case Op.or: case Op.xor: case Op.neg: case Op.add:
            // (not after lea; a store to the value's slot keeps the flags)
            if (!flagsLea && ins[v].ty >= Ty.i32 && !isFloat(ins[v].ty) && !isVec(ins[v].ty)) { flagsOf = v; flagsAt = code.n; }
            break;
        case Op.load:
            if (flagsAt == before) flagsAt = code.n;
            break;
        default: break;
    }
}
private __gshared bool flagsLea;

private void emitIns2(uint v)
{
    auto i = &ins[v];
    const ty = i.ty;
    if (isVec(ty) && i.op != Op.phi) { emitVec(v); return; }
    if (i.op == Op.vlane)
    {   // lane c of a vector whose lanes are as wide as the result
        const a = fp(i.a, X14);
        const d = dst(v);
        const wide = tyBytes(ty) == 8;
        if (isFloat(ty))
        {
            if (!i.c) fmovRR(d, a);
            else { rr(0x66, 0x0F70, false, d - 16, a - 16); b8(wide ? 0x4E : i.c); }
        }
        else
        {
            uint s = a;
            if (i.c) { rr(0x66, 0x0F70, false, X15 - 16, a - 16); b8(wide ? 0x4E : i.c); s = X15; }
            rr(0x66, 0x0F7E, wide, s - 16, d);
        }
        finish(v, d); return;
    }
    const w = ty == Ty.i64;
    switch (i.op)
    {
    case Op.param: case Op.phi: case Op.konst: case Op.globaddr: return;
    case Op.kreg: { const d = dst(v); movImm(d, constVal(v)); finish(v, d); return; }
    case Op.greg:
    {
        const d = dst(v);
        rm(0, 0x8D, true, d, Mem(NOREG, NOREG, 0, cast(int)i.a, symOf(*i)));
        finish(v, d);
        return;
    }
    case Op.ehreg:
        if (regOf[v] != NOREG) movRR(regOf[v], cast(ubyte)i.c); else if (slotOf[v] >= 0) rm(0, 0x89, true, cast(ubyte)i.c, slotMem(slotOf[v]));
        return;
    case Op.add: case Op.sub: case Op.and: case Op.or: case Op.xor:
    {
        static immutable ubyte[6] opcRM = [0x01, 0x29, 0, 0x21, 0x09, 0x31];
        static immutable ubyte[6] ext = [0, 5, 0, 4, 1, 6];
        const k = i.op - Op.add;
        flagsLea = false;
        const d = dst(v);
        if (isConst(i.b) && sconstVal(i.b, i.ty) == cast(int)sconstVal(i.b, i.ty))
        {
            const c = cast(int)sconstVal(i.b, i.ty);
            const a = gp(i.a, RAX);
            if (i.op == Op.add && d != a) { flagsLea = true; rm(0, 0x8D, w, d, Mem(cast(ubyte)a, NOREG, 0, c)); finish(v, d); return; }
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
        if (i.op == Op.add && ins[i.b].op == Op.shl && (ins[i.b].fl & Ffused))
        {
            const a = gp(i.a, RAX), x = gp(ins[i.b].a, R11);
            flagsLea = true;
            rm(0, 0x8D, w, d, Mem(cast(ubyte)a, cast(ubyte)x, cast(ubyte)constVal(ins[i.b].b), 0));
            finish(v, d); return;
        }
        const b = gp(i.b, R11), a = gp(i.a, RAX);
        if (d == b && d != a)
        {
            if (i.op != Op.sub) rr(0, opcRM[k], w, a, d);
            else { movRR(RAX, a, w); rr(0, 0x29, w, b, RAX); movRR(d, RAX, w); }
        }
        else if (i.op == Op.add && d != a && b != RSP) { flagsLea = true; rm(0, 0x8D, w, d, Mem(cast(ubyte)a, cast(ubyte)b, 0, 0)); }
        else { movRR(d, a, w); rr(0, opcRM[k], w, b, d); }
        finish(v, d); return;
    }
    case Op.mul:
    {
        const d = dst(v);
        if (isConst(i.b) && sconstVal(i.b, i.ty) == cast(int)sconstVal(i.b, i.ty))
        {
            const c = cast(int)sconstVal(i.b, i.ty);
            const a = gp(i.a, RAX);
            if (!mulBySmall(d, a, c, w)) { rr(0, 0x69, w, d, a); b32(c); }
            finish(v, d); return;
        }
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
        flagsLea = false;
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
            case 1: b8(0x0F); b8(0x9B); b8(0xC0); b8(0x41); b8(0x0F); b8(0x94); b8(0xC3); b8(0x44); b8(0x20); b8(0xD8); break;  // setnp al; sete r11b; and al,r11b
            case 2: b8(0x0F); b8(0x9A); b8(0xC0); b8(0x41); b8(0x0F); b8(0x95); b8(0xC3); b8(0x44); b8(0x08); b8(0xD8); break;  // setp al; setne r11b; or al,r11b
        }
        const d = dst(v); rr(0, 0x0FB6, false, d, RAX, true);
        finish(v, d); return;
    }
    case Op.sel:
    {
        // the condition first; then the values, which are made without changing the flags
        JC jc;
        const c = i.c;
        if (selOf == c && selAt == code.n) jc = selJc;          // (the select before was on the same condition)
        else if ((ins[c].op == Op.cmp || ins[c].op == Op.fcmp) && (ins[c].fl & Ffused)) jc = emitCmp(c);
        else { const r = gp(c, RAX); rr(0, 0x85, false, r, r); jc = JC(0, 0x5); }
        selJc = jc;
        keepFlags = true;
        const d = dst(v);
        uint x = i.a, y = i.b;          // d = x, then y where jc does not hold
        if (jc.kind == 2 || (jc.kind == 0 && !isVirtual(ins[y].op) && regOf[y] == d)) { x = i.b; y = i.a; } else jc = jcNot(jc);
        uint yr = isVirtual(ins[y].op) || regOf[y] == NOREG ? NOREG : regOf[y];
        if (yr == d) { movRR(R11, yr, w); yr = R11; }
        movRR(d, gp(x, d), w);
        if (yr == NOREG && isVirtual(ins[y].op)) yr = gp(y, R11);
        void cmov(uint cc)
        {
            if (yr != NOREG) rr(0, 0x0F40 | cc, w, d, yr);
            else rm(0, 0x0F40 | cc, w, d, slotMem(slotOf[y]));
        }
        if (jc.kind == 0) cmov(jc.cc);
        else { cmov(0x5); cmov(0xA); }       // not equal, or unordered
        keepFlags = false;
        finish(v, d);
        selOf = c; selAt = code.n;
        return;
    }
    case Op.umulh: case Op.smulh:
    {
        const b = gp(i.b, R11);
        movRR(RAX, gp(i.a, RAX));
        rr(0, 0xF7, true, i.op == Op.smulh ? 5 : 4, b);        // rdx:rax = rax * b
        const d = dst(v);
        movRR(d, RDX);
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
    case Op.fpair:
    {
        const d = dst(v);
        const a = fp(i.a, X14), b = fp(i.b, X15);
        if (d == b && d != a) { fmovRR(X14, a); rr(0, 0x0F14, false, X14 - 16, b - 16); fmovRR(d, X14); }
        else { fmovRR(d, a); rr(0, 0x0F14, false, d - 16, b - 16); }           // unpcklps
        finish(v, d); return;
    }
    case Op.flow:
    {
        const d = dst(v);
        if (isFloatVal(i.a)) fmovRR(d, fp(i.a, X14)); else fFromGp(d, gp(i.a, RAX), Ty.f32);
        finish(v, d); return;
    }
    case Op.ipair:
    {
        const d = dst(v);
        if (isFloatVal(i.b)) rr(0x66, 0x0F7E, false, fp(i.b, X15) - 16, R11); else movRR(R11, gp(i.b, R11), false);     // movd
        if (isFloatVal(i.a)) rr(0x66, 0x0F7E, false, fp(i.a, X15) - 16, RAX); else rr(0, 0x89, false, gp(i.a, RAX), RAX);
        rr(0, 0xC1, true, 4, R11); b8(32);
        rr(0, 0x09, true, R11, RAX);
        movRR(d, RAX);
        finish(v, d); return;
    }
    case Op.fhigh:
    {
        if (!isFloatVal(i.a))
        {
            const x = dst(v);
            movRR(RAX, gp(i.a, RAX)); rr(0, 0xC1, true, 5, RAX); b8(32); fFromGp(x, RAX, Ty.f32);
            finish(v, x); return;
        }
        const d = dst(v); const a = fp(i.a, X15);
        rr(0x66, 0x0F70, false, d - 16, a - 16); b8(0x55);                      // pshufd d, a, 1,1,1,1
        finish(v, d); return;
    }
    case Op.fsqrt:
    {
        const d = dst(v); const a = fp(i.a, X15);
        if (d != a) rr(0, 0x0F57, false, d - 16, d - 16);     // xorps d, d: the result does not wait for what d held
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F51, false, d - 16, a - 16);
        finish(v, d); return;
    }
    case Op.cvtff:
    {
        const d = dst(v); const a = fp(i.a, X15);
        if (d != a) rr(0, 0x0F57, false, d - 16, d - 16);
        rr(ins[i.a].ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F5A, false, d - 16, a - 16);
        finish(v, d); return;
    }
    case Op.i2f:
    {
        const d = dst(v); const a = gp(i.a, RAX);
        rr(0, 0x0F57, false, d - 16, d - 16);                 // xorps d, d
        rr(ty == Ty.f32 ? 0xF3 : 0xF2, 0x0F2A, i.c == 64, d - 16, a);
        finish(v, d); return;
    }
    case Op.u2f:
    {
        const d = dst(v);
        const pfx = ty == Ty.f32 ? 0xF3 : 0xF2;
        movRR(RAX, gp(i.a, RAX));
        rr(0, 0x0F57, false, d - 16, d - 16);           // xorps d, d
        rr(0, 0x85, true, RAX, RAX);                    // test rax, rax
        b8(0x78); const j1 = code.n; b8(0);             // js L1
        rr(pfx, 0x0F2A, true, d - 16, RAX);
        b8(0xEB); const j2 = code.n; b8(0);             // jmp L2
        code[j1] = cast(ubyte)(code.n - (j1 + 1));
        movRR(R11, RAX);
        rr(0, 0xD1, true, 5, RAX);                      // shr rax, 1
        rr(0, 0x83, false, 4, R11); b8(1);              // and r11d, 1
        rr(0, 0x09, true, R11, RAX);                    // or rax, r11
        rr(pfx, 0x0F2A, true, d - 16, RAX);
        rr(pfx, 0x0F58, false, d - 16, d - 16);         // add d, d
        code[j2] = cast(ubyte)(code.n - (j2 + 1));
        finish(v, d); return;
    }
    case Op.f2i:
    {
        const d = dst(v); const a = fp(i.a, X14);
        const pfx = (i.c & 1) ? 0xF3 : 0xF2;
        rr(pfx, 0x0F2C, w, d, a - 16);
        if (i.c & 2)
        {   // round down: one less if the truncated value is above (not if a is a NaN)
            rr(0, 0x0F57, false, X15 - 16, X15 - 16);
            rr(pfx, 0x0F2A, w, X15 - 16, d);
            rr((i.c & 1) ? 0 : 0x66, 0x0F2E, false, X15 - 16, a - 16);     // ucomis
            b8(0x41); b8(0x0F); b8(0x97); b8(0xC3);                         // seta r11b
            rr(0, 0x0FB6, false, R11, R11, true);                           // movzx r11d, r11b
            rr(0, 0x29, w, R11, d);                                         // sub d, r11
        }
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
        if (!isVirtual(ins[val].op) && (ins[val].fl & Ffused))
        {   // made in memory
            static immutable ubyte[6] storeMR = [0x01, 0x29, 0, 0x21, 0x09, 0x31];
            static immutable ubyte[6] storeExt = [0, 5, 0, 4, 1, 6];
            auto o = &ins[val];
            const k = o.op - Op.add, pfx = ty == Ty.i16 ? 0x66 : 0;
            if (isConst(o.b))
            {
                const c = sconstVal(o.b, ty);
                if (c == cast(int)c)
                {
                    auto m = addrMem(i.a, cast(int)i.c);
                    if (ty == Ty.i8) rmImm(0, 0x80, false, storeExt[k], m, cast(uint)c, 1);
                    else if (c >= -128 && c <= 127) rmImm(pfx, 0x83, w, storeExt[k], m, cast(uint)c, 1);
                    else rmImm(pfx, 0x81, w, storeExt[k], m, cast(uint)c, ty == Ty.i16 ? 2 : 4);
                    return;
                }
            }
            const r = gp(o.b, RAX);
            auto m = addrMem(i.a, cast(int)i.c);
            if (ty == Ty.i8) rm(0, storeMR[k] - 1, false, r, m, true);
            else rm(pfx, storeMR[k], w, r, m);
            return;
        }
        if (isConst(val) && sconstVal(val, ty) == cast(int)sconstVal(val, ty))
        {
            auto m = addrMem(i.a, cast(int)i.c);
            const c = cast(uint)sconstVal(val, ty);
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
        // (the address in rax if it is not in a register: what is copied then goes through r11 or the vector register)
        uint s = gp(i.b, R11);
        const d = gp(i.a, RAX);
        const bool viaX = d == RAX;
        Mem S(uint o) { return Mem(cast(ubyte)s, NOREG, 0, o); }
        Mem D(uint o) { return Mem(cast(ubyte)d, NOREG, 0, o); }
        uint o = 0;
        // 16 bytes at a time through the scratch vector register: movups
        if (i.c >= 16)
            for (; o + 16 <= i.c; o += 16) { rm(0, 0x0F10, false, X15 - 16, S(o)); rm(0, 0x0F11, false, X15 - 16, D(o)); }
        for (; o + 8 <= i.c; o += 8)
        {
            if (viaX) { fload(X15, S(o), Ty.f64); fstore(D(o), X15, Ty.f64); }
            else { rm(0, 0x8B, true, RAX, S(o)); rm(0, 0x89, true, RAX, D(o)); }
        }
        for (; o + 4 <= i.c; o += 4)
        {
            if (viaX) { fload(X15, S(o), Ty.f32); fstore(D(o), X15, Ty.f32); }
            else { rm(0, 0x8B, false, RAX, S(o)); rm(0, 0x89, false, RAX, D(o)); }
        }
        const t = viaX ? R11 : RAX;
        for (bool again; o < i.c; o++, again = true)
        {
            if (again && s == R11 && t == R11) s = gp(i.b, R11);
            rm(0, 0x0FB6, false, t, S(o)); rm(0, 0x88, false, t, D(o), true);
        }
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
        // as the code generator has it: what is 16 bytes or more is aligned to 16 (core.atomic relies on it)
        const al = fo.alignment >= 16 || fo.size >= 16 ? 16 : 8;
        if (al == 16) align16 = true;
        off = (off + al - 1) & ~(al - 1);
        fo.offset = off;
        off += (fo.size + 7) & ~7;
        if (!fo.size) off += 8;
    }
    spillBase = off;
    off += nSpill * (wideFp ? 16 : 8);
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
    frameAnchorOff = anchor;
    debugLocs();
    lineRecs.n = 0; lastLine = 0; endLine = 0;
    code.n = 0; relocs.n = 0; fixups.n = 0; moves.n = 0; cfas.n = 0; npatch = 0; swTab.n = 0; ehSites.n = 0;
    if (code.cap < 4096) code.grow(4096);
    for (uint m = usedCallee & 0xFFFF; m; m &= m - 1)
    {
        const r = bsf(m);
        if (r & 8) b8(0x41); b8(0x50 | (r & 7)); cfas.push(Cfa(code.n, cast(ubyte)r));
    }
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
        foreach (v; eb.first .. eb.last)
            if (ins[v].op == Op.param && (ins[v].fl & Flive) && homeOf[v] >= 0 && regOf[v] != NOREG) storeHome(v);
    }
    blockLabel.setLen(B.n);
    findTrampolines();
    orderBlocks();
    foreach (ri; 0 .. emitOrder.n)
    {
        const bi = emitOrder[ri];
        flagsOf = selOf = none;
        auto blk = &B[bi];
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        blockLabel[bi] = code.n;
        if (bi != entry && isTrampoline(bi)) continue;
        foreach (p; bStart[bi] .. bEnd[bi])
        {
            if (code.n + 512 > code.cap) code.grow(code.n + 512);
            noteLine(order[p], code.n);
            emitIns(order[p]);
            if (reloadVals.n) afterIns(order[p], p);
        }
        uint next = none;
        foreach (rj; ri + 1 .. emitOrder.n) if (!isTrampoline(emitOrder[rj])) { next = emitOrder[rj]; break; }
        final switch (blk.term)
        {
            case Term.none: case Term.exit: b8(0x0F); b8(0x0B); break;      // ud2
            case Term.ret: noteEndLine(code.n); epilogue(); break;
            case Term.retv:
            {
                const m0 = moves.n;
                moves.push(Move(retReg1, blk.cond));
                if (blk.retHi != none && retReg2 != noReg) moves.push(Move(retReg2, blk.retHi));
                parallelMoves(m0);
                noteEndLine(code.n);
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
                else if (!hasPhiMoves(bi, blk.s1))
                {
                    jcc(jcNot(jc), blk.s1);
                    phiMoves(bi, blk.s0);
                    if (thread(blk.s0) != next) jmpTo(blk.s0);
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
                findRuns(bi);
                if (useJumpTable(blk.s1 - 1)) jumpTable(bi, next); else searchSwitch(bi, next);
                break;
            }
        }
    }
    // the moves on the way from a throwing call to a handler: the unwinder leaves rax and rdx set
    lpStubs.n = 0;
    foreach (ref es; ehSites[])
    {
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        if (!hasPhiMoves(es.blk, es.handler)) { es.lpad = blockLabel[thread(es.handler)]; continue; }
        es.lpad = code.n;
        const nr = relocs.n, nf = fixups.n;
        mvTmp = R11;
        phiMoves(es.blk, es.handler);
        mvTmp = RAX;
        if (nr == relocs.n && nf == fixups.n)
        {   // the same moves as an earlier landing pad of this handler?
            import core.stdc.string : memcmp;
            const len = code.n - es.lpad;
            bool same = false;
            for (uint k = 0; k + 3 <= lpStubs.n; k += 3)
            {
                if (lpStubs[k] != es.handler || lpStubs[k + 2] != len) continue;
                if (memcmp(code.p + lpStubs[k + 1], code.p + es.lpad, len) == 0) { code.n = es.lpad; es.lpad = lpStubs[k + 1]; same = true; break; }
            }
            if (same) continue;
            lpStubs.push(es.handler); lpStubs.push(es.lpad); lpStubs.push(len);
        }
        jmpTo(es.handler);
    }
    resolveJumps();
}

/// Returns: 2 if it is worth a register in a loop to have the constant v (see keepConstants), else 0
private uint constCost(uint v)
{
    if (ins[v].op == Op.globaddr) return 2;
    const c = sconstVal(v);
    return ins[v].ty == Ty.i64 && c != cast(int)c ? 2 : 0;
}

/// Allocate registers and generate the code of the function in SSA form into this module's buffer
public void x64Generate(Symbol* sfunc)
{
    gpCallerSaved = x64CallerSaved; gpCalleeSaved = x64CalleeSaved;
    // rcx and rdx are left to the instructions that need them, where there are any
    bool rcx = true, rdx = true;
    static immutable ubyte[Op.max + 1] fixed = () {
        ubyte[Op.max + 1] t;
        foreach (op; [Op.shl, Op.shr, Op.sar, Op.rol, Op.ror]) t[op] = 1;
        foreach (op; [Op.umulh, Op.smulh, Op.sdiv, Op.udiv, Op.smod, Op.umod, Op.callhi, Op.ehreg]) t[op] = 2;
        return t;
    }();
    foreach (ref i; ins[])
    {
        const f = fixed[i.op];
        if (!f || !(i.fl & Flive)) continue;
        if (f == 2) rdx = false;
        else if (!isConst(i.b)) rcx = false;
    }
    bool loops = false;
    foreach (ri; 0 .. rpoList.n) if (B[rpoList[ri]].loop != none) { loops = true; break; }
    foreach (ref b; B[]) if (b.reach && b.term == Term.inv) rdx = false;
    if (rcx) gpCallerSaved |= 1 << RCX;
    if (rdx) gpCallerSaved |= 1 << RDX;
    gpReloadOk = gpCallerSaved & ~(1 << RDX); fpReloadOk = xmmAlloc & ~3u;     // (not rax, rdx, xmm0, xmm1: call results)
    fpCallerSaved = xmmAlloc; fpCalleeSaved = 0; fpBase = 16; fuseLoads = true; fuseStores = true; fuseScaled = true; fuseTests = true; fuseBits = false; fuseIndexOffs = true; fuseMulAdd = false; fuseExtIndex = false;
    wideFp = false;
    import dmd.backend.kern.vec : vectorised;
    if (vectorised)     // (only the vectoriser makes v4 values)
        foreach (v; 0 .. ins.n) if (isVec(ins[v].ty) && (ins[v].fl & Flive)) { wideFp = true; fpCallerSaved &= ~(1u << (X13 - 16)); fpReloadOk &= fpCallerSaved; break; }
    import dmd.backend.kern.ssa : SubTime;
    constsWhole = true;
    { auto t = SubTime(4); if (loops) keepConstants(true, &constCost); layout(); callsLeft(); }
    { auto t = SubTime(5); liveness(); }
    { auto t = SubTime(6); regalloc(); remakeConstants(); }
    { auto t = SubTime(7); emit(); }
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
    writeDebug(sfunc, base, 7);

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
    writeEhTable(sfunc);
    sfunc.Sfunc.Fflags &= ~Fnothrow;
    if (!hasCalls) sfunc.Sfunc.Fflags |= Fnothrow;
}
