/**
 * Fast backend kernel: AArch64 emission, and writing the result to the object file.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/a64.d, backend/kern/a64.d)
 */

module dmd.backend.kern.a64;

import dmd.backend.cc;
import core.bitop : bsf;
import dmd.backend.cdef;
import dmd.backend.code;
import dmd.backend.global;
import dmd.backend.obj;
import dmd.backend.symbol;
import dmd.backend.ty : mTYvolatile, tyfunc;
import dmd.backend.x86.code_x86 : CF;
import dmd.backend.arm.instr : encodeNImmrImms;
import dmd.backend.dwarfdbginf : dwarf_CFA_set_loc, dwarf_CFA_set_reg_offset, dwarf_CFA_offset;

import dmd.backend.kern.ssa;
import dmd.backend.kern.lower;
import dmd.backend.kern.alloc;

nothrow:

private:

/* Registers: x0..x30 are 0..30, 31 is sp or the zero register; v0..v31 are 32..63.
 * Never allocated: x13 (scratch of the encoder: addresses and constants that do not fit an instruction),
 * x14 and x15 (index and base of an address; the unwinder's values on the way to a handler),
 * x16 (second operand, target of an indirect call), x17 (first operand, result going to the frame),
 * x18 (the platform's), x29, x30; v30 and v31.
 */
enum : ubyte { X0 = 0, X1 = 1, TADDR = 13, TIDX = 14, TBASE = 15, TB = 16, TA = 17, X29 = 29, X30 = 30, SP = 31, ZR = 31, V0 = 32, V30 = 62, V31 = 63, NOREG = 0xFF }
enum uint a64CallerSaved = 0x1FFF;              // x0..x12
enum uint a64CalleeSaved = 0x1FF8_0000;         // x19..x28
enum uint a64FpCallerSaved = 0x3FFF_00FF;       // v0..v7, v16..v29
enum uint a64FpCalleeSaved = 0x0000_FF00;       // v8..v15 (their low halves)

struct Reloc { uint at; void* sym; ubyte kind; }    // kind 0: call, 1: page of the address (adrp), 2: offset in the page
/// A branch to resolve
struct Fix { uint at; uint tgt; ubyte kind; }
enum : ubyte { FixCond = 1, FixLocal = 2, FixTest = 4, FixTable = 8 }          // 19 bit displacement, not 26; tgt is a code position, not a block
struct Cfa { uint at; ubyte kind; ubyte reg; int off; }     // kind 0: the CFA is reg + off; 1: reg is saved at CFA + off

__gshared
{
    Vec!Fix fixups;
    Vec!Reloc relocs;
    Vec!Cfa cfas;
    Vec!uint swOrder, swDflt, swStub;
    bool useTbz;
    uint epilogueAt;        // where the epilogue is, or none
    Vec!uint stubs;         // landing pads with moves: handler, offset, length of the moves
    Vec!uint ehStub;        // per block: the landing pad without moves that leads to it, or none
    uint saveSize;          // frame record and saved registers
    bool needRecord;
}

// ---------------------------------------------------------------- encoder

struct Mem { ubyte base = NOREG, index = NOREG, shift; int disp; void* sym; ubyte ext; }    // ext: index is 0 64 bits, 1 a 32 bit one zero extended, 2 sign extended

void w32(uint v) { pragma(inline, true); if (code.n + 4 > code.cap) code.grow(code.n + 64); *cast(uint*)(code.p + code.n) = v; code.n += 4; }
uint R(uint r) { pragma(inline, true); return r & 31; }
uint sf(bool w) { pragma(inline, true); return w ? 0x8000_0000 : 0; }

void movRR(uint d, uint s, bool w = true) { if (d != s) w32(sf(w) | 0x2A0003E0 | (s << 16) | d); }
__gshared bool wideFp;          // the function has 128-bit vectors: floating point registers move and spill whole
void fmovRR(uint d, uint s)
{
    if (d == s) return;
    if (wideFp) w32(0x4EA01C00 | (R(s) << 16) | (R(s) << 5) | R(d));    // mov vd.16b, vs.16b
    else w32(0x1E604000 | (R(s) << 5) | R(d));
}
void gpFromF(uint d, uint s) { w32(0x9E660000 | (R(s) << 5) | d); }
/// The 8-bit immediate of fmov for a floating point constant, or -1 if it has none
int fmovImm8(ulong bits, ubyte ty)
{
    if (ty == Ty.f32)
    {
        const x = cast(uint)bits;
        if (x & 0x7FFFF) return -1;
        const b = (x >> 29) & 1;
        if (((x >> 25) & 0x1F) != (b ? 0x1F : 0) || ((x >> 30) & 1) == b) return -1;
        return cast(int)(((x >> 31) << 7) | (b << 6) | ((x >> 19) & 0x3F));
    }
    if (bits & 0xFFFF_FFFF_FFFF) return -1;
    const b = cast(uint)((bits >> 61) & 1);
    if (((bits >> 54) & 0xFF) != (b ? 0xFF : 0) || ((bits >> 62) & 1) == b) return -1;
    return cast(int)(((bits >> 63) << 7) | (b << 6) | ((bits >> 48) & 0x3F));
}
/// A floating point register from a constant
void fConst(uint d, ulong bits, ubyte ty)
{
    if (bits == 0) { fFromGp(d, ZR, ty); return; }
    const k = fmovImm8(bits, ty);
    if (k >= 0) { w32(0x1E201000 | ((ty == Ty.f32 ? 0 : 1) << 22) | (k << 13) | R(d)); return; }
    movImm(TADDR, bits); fFromGp(d, TADDR, ty);
}
void fFromGp(uint d, uint s, ubyte ty) { w32((ty == Ty.f32 ? 0x1E270000 : 0x9E670000) | (s << 5) | R(d)); }

/// The logical instruction opc (0 and, 1 orr, 2 eor, 3 ands) with an immediate, if the immediate can be encoded
bool logImm(uint opc, bool w, uint d, uint n, ulong v)
{
    if (!w) { v &= 0xFFFF_FFFF; v |= v << 32; }
    uint N, immr, imms;
    if (!encodeNImmrImms(v, N, immr, imms)) return false;
    if (!w && N) return false;
    w32(sf(w) | (opc << 29) | 0x12000000 | (N << 22) | (immr << 16) | (imms << 10) | (R(n) << 5) | R(d));
    return true;
}

void movImm(uint d, ulong v)
{
    if (v <= 0xFFFF_FFFF)
    {
        const lo = cast(uint)v & 0xFFFF, hi = cast(uint)v >> 16;
        if (hi == 0) w32(0x52800000 | (lo << 5) | d);
        else if (lo == 0) w32(0x52A00000 | (hi << 5) | d);
        else if (hi == 0xFFFF) w32(0x12800000 | ((~lo & 0xFFFF) << 5) | d);
        else if (lo == 0xFFFF) w32(0x12A00000 | ((~hi & 0xFFFF) << 5) | d);
        else if (!logImm(1, false, d, ZR, v)) { w32(0x52800000 | (lo << 5) | d); w32(0x72A00000 | (hi << 5) | d); }
        return;
    }
    uint nz = 0, nf = 0;
    foreach (k; 0 .. 4) { const c = cast(uint)(v >> (16 * k)) & 0xFFFF; if (c != 0) nz++; if (c != 0xFFFF) nf++; }
    if (nz > 1 && nf > 1 && logImm(1, true, d, ZR, v)) return;
    const neg = nf < nz;
    bool first = true;
    foreach (k; 0 .. 4)
    {
        const c = cast(uint)(v >> (16 * k)) & 0xFFFF;
        if (c == (neg ? 0xFFFF : 0)) continue;
        if (first) w32((neg ? 0x92800000 : 0xD2800000) | (k << 21) | ((neg ? ~c & 0xFFFF : c) << 5) | d);
        else w32(0xF2800000 | (k << 21) | (c << 5) | d);
        first = false;
    }
    if (first) w32(0x92800000 | d);     // all ones
}

/// d = n + imm, where d and n may be the stack pointer
void addImm(uint d, uint n, long imm, bool w = true)
{
    if (imm == 0) { if (d != n || !w) { if (d == SP || n == SP) w32(sf(w) | 0x11000000 | (R(n) << 5) | R(d)); else movRR(d, n, w); } return; }
    const sub = imm < 0;
    const ulong u = sub ? -imm : imm;
    const op = sf(w) | (sub ? 0x51000000 : 0x11000000);
    if (u < (1 << 24))
    {
        uint s = n;
        if (u & 0xFFF) { w32(op | ((cast(uint)u & 0xFFF) << 10) | (R(s) << 5) | R(d)); s = d; }
        if (u >> 12) w32(op | 0x400000 | (cast(uint)(u >> 12) << 10) | (R(s) << 5) | R(d));
        return;
    }
    if (n == TADDR) { bail("address offset"); return; }
    movImm(TADDR, u);
    // the extended register form: register 31 is the stack pointer
    w32(sf(w) | (sub ? 0x4B206000 : 0x0B206000) | (TADDR << 16) | (R(n) << 5) | R(d));
}

/// d = the address of the symbol + off
void symAddr(uint d, void* sym, long off, bool descriptor = false)
{
    import dmd.backend.machobj : MachObj_isGOTRef;
    Symbol* s = cast(Symbol*)sym;
    relocs.push(Reloc(code.n, sym, 1));
    w32(0x90000000 | d);                                    // adrp d, sym@PAGE
    const isFunc = tyfunc(s.ty()) && (s.Sclass == SC.global || s.Sclass == SC.extern_ || s.Sclass == SC.comdat);
    relocs.push(Reloc(code.n, sym, 2));
    if (config.objfmt == OBJ_MACH && (MachObj_isGOTRef(s) || isFunc || descriptor))
        w32(0xF9400000 | (d << 5) | d);                     // ldr d, [d, sym@GOTPAGEOFF]
    else
        w32(0x91000000 | (d << 5) | d);                     // add d, d, sym@PAGEOFF
    if (off) addImm(d, d, off);
}

/// Load or store register rt (a floating point register if fp) of 1 << szlog bytes
/// The register and bit number tested by (x & 2^b), or ((x >> k) & 2^b) with the shift folded in
uint bitOf(uint and_, out ubyte bit)
{
    auto a = &ins[and_];
    const ulong m = a.ty == Ty.i64 ? constVal(a.b) : cast(uint)constVal(a.b);
    while (!((m >> bit) & 1)) bit++;
    auto sh = &ins[a.a];
    if ((sh.op == Op.shr || sh.op == Op.sar) && (sh.fl & Ffused)) { bit += cast(ubyte)constVal(sh.b); return gp(sh.a, TA); }
    return gp(a.a, TA);
}

/// The option field of a register offset for index extension ext: lsl, uxtw, sxtw
uint extOpt(ubyte ext) { return ext == 0 ? 0x6000 : ext == 1 ? 0x4000 : 0xC000; }

/// d = m.base + the index of m, extended and shifted
void addIndex(uint d, ref const Mem m)
{
    if (m.ext == 0) w32(0x8B000000 | (m.index << 16) | (m.shift << 10) | (R(m.base) << 5) | d);
    else w32(0x8B200000 | (m.index << 16) | ((m.ext == 1 ? 2 : 6) << 13) | (m.shift << 10) | (R(m.base) << 5) | d);   // add d, base, w, uxtw/sxtw #shift
}

void ldst(bool load, uint szlog, bool fp, uint rt, Mem m)
{
    const op = ((szlog & 3) << 30) | (fp ? 0x0400_0000 : 0) | (load ? 0x0040_0000 : 0) | (szlog == 4 ? 0x0080_0000 : 0) | R(rt);   // (q: size 0, opc 1x)
    if (m.sym) { symAddr(TADDR, m.sym, 0); m.base = TADDR; m.sym = null; }
    if (m.index != NOREG)
    {
        if (m.disp == 0 && (m.shift == 0 || m.shift == szlog))
        {
            w32(op | 0x38200800 | extOpt(m.ext) | (m.index << 16) | (m.shift ? 0x1000 : 0) | (R(m.base) << 5));
            return;
        }
        addIndex(TADDR, m);     // add x13, base, index, lsl shift
        m.base = TADDR;
    }
    const d = m.disp;
    if (d >= 0 && (d & ((1 << szlog) - 1)) == 0 && (d >> szlog) < 4096)
        w32(op | 0x39000000 | ((d >> szlog) << 10) | (R(m.base) << 5));
    else if (d >= -256 && d <= 255)
        w32(op | 0x38000000 | ((d & 0x1FF) << 12) | (R(m.base) << 5));
    else
    {
        addImm(TADDR, m.base, d);
        w32(op | 0x39000000 | (TADDR << 5));
    }
}

/// d = the address m
void lea(uint d, Mem m)
{
    if (m.sym) { symAddr(d, m.sym, m.disp); return; }
    if (m.index != NOREG)
    {
        addIndex(d, m);
        if (m.disp) addImm(d, d, m.disp);
        return;
    }
    addImm(d, m.base, m.disp);
}

uint szlogOf(ubyte ty) { return ty == Ty.i8 ? 0 : ty == Ty.i16 ? 1 : ty == Ty.i32 || ty == Ty.f32 ? 2 : 3; }

Mem slotMem(int slot) { return Mem(SP, NOREG, 0, cast(int)(spillBase + slot * (wideFp ? 16 : 8))); }
void ldSlot(uint r, int slot) { ldst(true, r >= V0 && wideFp ? 4 : 3, r >= V0, r, slotMem(slot)); }
void stSlot(uint r, int slot) { ldst(false, r >= V0 && wideFp ? 4 : 3, r >= V0, r, slotMem(slot)); }

Mem frameMem(uint obj, int off)
{
    if (obj == outObj) return Mem(SP, NOREG, 0, off);
    // a parameter passed on the stack is above the frame and the saved registers
    if (frameObjs[obj].stackParam) return Mem(SP, NOREG, 0, cast(int)(frameSize + saveSize + frameObjs[obj].offset + off));
    return Mem(SP, NOREG, 0, frameObjs[obj].offset + off);
}
void* symOf(ref Ins i) { return cast(void*)cast(size_t)(i.b | (cast(ulong)i.c << 32)); }

/// A general register holding v, materialising constants, addresses and spilled values in `scratch`
uint gp(uint v, uint scratch)
{
    auto i = &ins[v];
    switch (i.op)
    {
        case Op.konst: movImm(scratch, constVal(v)); return scratch;
        case Op.frameaddr: lea(scratch, frameMem(i.c, cast(int)i.a)); return scratch;
        case Op.globaddr: symAddr(scratch, symOf(*i), cast(int)i.a); return scratch;
        default: break;
    }
    if (i.fl & Ffused)
    {
        if (i.op == Op.shr || i.op == Op.sar)
        {   // a shift folded into a bit test, used on its own
            const a = gp(i.a, scratch);
            const w = i.ty == Ty.i64;
            const n = cast(uint)constVal(i.b);
            w32((i.op == Op.shr ? (w ? 0xD340FC00 : 0x53007C00) : (w ? 0x9340FC00 : 0x13007C00)) | (n << 16) | (a << 5) | scratch);
            return scratch;
        }
        if (i.op == Op.sext || i.op == Op.zext)
        {   // an extended index used on its own
            const a = gp(i.a, scratch);
            w32(i.op == Op.sext ? 0x93407C00 | (a << 5) | scratch : 0x2A0003E0 | (a << 16) | scratch);
            return scratch;
        }
        if (i.op == Op.shl)
        {   // a scaled index used on its own
            const a = gp(i.a, scratch);
            const s = cast(uint)constVal(i.b);
            w32(0xD3400000 | (((64 - s) & 63) << 16) | ((63 - s) << 10) | (a << 5) | scratch);
            return scratch;
        }
        lea(scratch, addrMem(v, 0));
        return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    ldSlot(scratch, slotOf[v]);
    return scratch;
}
uint fp(uint v, uint scratch)
{
    auto i = &ins[v];
    if (i.op == Op.konst)
    {
        fConst(scratch, constVal(v), i.ty); return scratch;
    }
    if (regOf[v] != NOREG) return regOf[v];
    ldSlot(scratch, slotOf[v]);
    return scratch;
}
/// A value in a register with a home slot is stored there where it is made, and those needed
/// after a call are loaded again after it
void afterIns(uint v, uint p)
{
    if (homeOf[v] >= 0 && regOf[v] != NOREG && ins[v].op != Op.param) stSlot(regOf[v], homeOf[v]);
    const op = ins[v].op;
    if (op != Op.call && op != Op.tlsaddr) return;
    foreach (k; 0 .. reloadVals.n)
    {
        const w = reloadVals[k];
        if (regOf[w] != NOREG && pos[w] < p && p < iend[w]) ldSlot(regOf[w], homeOf[w]);
    }
}
/// Register the result of v is computed into; finish() stores it if v lives in the frame
uint dst(uint v) { return regOf[v] != NOREG ? regOf[v] : isFloatVal(v) ? V30 : TA; }
void finish(uint v, uint r)
{
    if (regOf[v] != NOREG) return;
    if (slotOf[v] < 0) return;
    stSlot(r, slotOf[v]);
}
/// The value in physical register r is the result of v
void resultFrom(uint v, uint r)
{
    if (regOf[v] == NOREG) { if (slotOf[v] >= 0) stSlot(r, slotOf[v]); return; }
    const d = regOf[v];
    if (d >= V0) { if (r >= V0) fmovRR(d, r); else fFromGp(d, r, Ty.f64); }
    else if (r >= V0) gpFromF(d, r);
    else movRR(d, r);
}

Mem addrMem(uint base, int off)
{
    auto i = &ins[base];
    if (i.op == Op.frameaddr) return frameMem(i.c, cast(int)i.a + off);
    if (i.op == Op.globaddr) return Mem(NOREG, NOREG, 0, cast(int)i.a + off, symOf(*i));
    if (i.op == Op.add && (i.fl & Ffused))
    {
        Mem m; m.disp = off;
        m.base = cast(ubyte)gp(i.a, TBASE);
        auto j = &ins[i.b];
        uint x = i.b;
        if (j.op == Op.shl && (j.fl & Ffused)) { x = j.a; m.shift = cast(ubyte)constVal(j.b); }
        auto e = &ins[x];
        if ((e.op == Op.sext || e.op == Op.zext) && (e.fl & Ffused)) { m.ext = e.op == Op.sext ? 2 : 1; x = e.a; }
        m.index = cast(ubyte)gp(x, TIDX);
        return m;
    }
    return Mem(cast(ubyte)gp(base, TBASE), NOREG, 0, off);
}

immutable ubyte[10] ccTab = [0, 1, 11, 13, 12, 10, 3, 9, 8, 2];

/// What a branch tests: a condition on the flags (kind 0), a register being zero (1) or not zero (2)
/// a bit of a register being clear (3) or set (4)
struct JC { ubyte kind; ubyte cc; ubyte reg; bool w; ubyte bit; }
JC jcNot(JC j) { if (j.kind == 0) j.cc ^= 1; else j.kind = cast(ubyte)((j.kind <= 2 ? 3 : 7) - j.kind); return j; }

/// The value of v extended from its 8 or 16 bits, in scratch
uint extNarrow(uint r, ubyte ty, bool signed, uint scratch)
{
    const imms = ty == Ty.i8 ? 7 : 15;
    w32((signed ? 0x13000000 : 0x53000000) | (imms << 10) | (r << 5) | scratch);
    return scratch;
}

/// Are the bits of the register of v above those of the narrow type ty known to be zero?
bool zeroExtended(uint v, ubyte ty)
{
    auto i = &ins[v];
    const bits = ty == Ty.i8 ? 8 : 16;
    switch (i.op)
    {
        case Op.load: return i.ty <= ty && !(i.fl & Ffused);
        case Op.cmp: case Op.fcmp: return true;
        case Op.zext: return i.c <= bits;
        case Op.konst: return constVal(v) < (1UL << bits);
        case Op.and: return isConst(i.b) && constVal(i.b) < (1UL << bits) && !(i.fl & Ffused);
        default: return false;
    }
}

/// Set the flags for compare instruction v, or pick the register to test; gives the condition under which it is true
JC emitCmp(uint v, bool forBranch)
{
    auto i = &ins[v];
    if (i.op == Op.fcmp)
    {
        const c = cast(Cond)(i.c & 15);
        const bz = isConst(resolve(i.b)) && constVal(resolve(i.b)) == 0;
        const a = fp(i.a, V30);
        if (bz) w32(0x1E202008 | (i.ty == Ty.f64 ? 0x400000 : 0) | (R(a) << 5));     // fcmp a, #0.0
        else
        {
            const b = fp(i.b, V31);
            w32(0x1E202000 | (i.ty == Ty.f64 ? 0x400000 : 0) | (R(b) << 16) | (R(a) << 5));
        }
        JC j;
        final switch (c)
        {
            case Cond.eq: j.cc = 0; break;
            case Cond.ne: j.cc = 1; break;
            case Cond.lt: j.cc = 4; break;      // mi
            case Cond.le: j.cc = 9; break;      // ls
            case Cond.gt: j.cc = 12; break;
            case Cond.ge: j.cc = 10; break;
            case Cond.ult: case Cond.ule: case Cond.ugt: case Cond.uge: assert(0);
        }
        return (i.c & condNeg) ? jcNot(j) : j;
    }
    const cond = cast(Cond)i.c;
    JC jc = JC(0, ccTab[cond]);
    const w = i.ty == Ty.i64;
    const narrow = i.ty == Ty.i8 || i.ty == Ty.i16;
    const signed = cond >= Cond.lt && cond <= Cond.ge;
    if (ins[i.a].op == Op.and && (ins[i.a].fl & Ffused))
    {   // test bits
        const ulong mask = w ? constVal(ins[i.a].b) : cast(uint)constVal(ins[i.a].b);
        if (forBranch && useTbz && mask && !(mask & (mask - 1)))
        {
            ubyte bit; const x = bitOf(i.a, bit);
            return JC(cond == Cond.eq ? 3 : 4, 0, cast(ubyte)x, w, bit);
        }
        const x = gp(ins[i.a].a, TA);
        if (!logImm(3, w, ZR, x, mask))
        {
            movImm(TB, mask);
            w32(sf(w) | 0x6A00001F | (TB << 16) | (x << 5));
        }
        return jc;
    }
    uint a = gp(i.a, TA);
    if (narrow && (signed || !zeroExtended(i.a, i.ty))) a = extNarrow(a, i.ty, signed, TA);
    if (isConst(i.b))
    {
        long c = sconstVal(i.b);
        if (c == 0 && forBranch && useTbz && !narrow && (cond == Cond.lt || cond == Cond.ge))
            return JC(cond == Cond.ge ? 3 : 4, 0, cast(ubyte)a, w, w ? 63 : 31);
        if (narrow && !signed) c &= i.ty == Ty.i8 ? 0xFF : 0xFFFF;
        if (c == 0 && forBranch && (cond == Cond.eq || cond == Cond.ne))
            return JC(cond == Cond.eq ? 1 : 2, 0, cast(ubyte)a, w);
        if (c >= 0 && c < 4096) { w32(sf(w) | 0x7100001F | (cast(uint)c << 10) | (a << 5)); return jc; }
        if (c < 0 && c > -4096) { w32(sf(w) | 0x3100001F | (cast(uint)-c << 10) | (a << 5)); return jc; }
        movImm(TB, w ? cast(ulong)c : cast(uint)c);
        w32(sf(w) | 0x6B00001F | (TB << 16) | (a << 5));
        return jc;
    }
    uint b = gp(i.b, TB);
    if (narrow && (signed || !zeroExtended(i.b, i.ty))) b = extNarrow(b, i.ty, signed, TB);
    w32(sf(w) | 0x6B00001F | (b << 16) | (a << 5));
    return jc;
}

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
    void stReg(uint r, int slot, ubyte fty) { stSlot(r, slot); }
    void ldReg(uint r, int slot, ubyte fty) { ldSlot(r, slot); }
    void made(uint k)
    {   // a constant or an address
        const d = mv[k].d; const s = mv[k].s;
        const sflt = isFloatVal(s);
        if (d >= 0x100)
        {
            if (sflt) stReg(fp(s, V31), d - 0x100, ins[s].ty); else stReg(gp(s, TA), d - 0x100, Ty.f64);
        }
        else if (d >= V0)
        {
            if (sflt) { const r = fp(s, d); fmovRR(d, r); }
            else fFromGp(d, gp(s, TA), Ty.f64);
        }
        else if (sflt) gpFromF(d, fp(s, V31));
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
            const ubyte fty = (s & 0x8000_0000) || !isFloatVal(s) ? Ty.f64 : ins[s].ty;
            if (d >= 0x100)
            {
                if (sl < 0x100) stReg(sl, d - 0x100, fty);
                else
                {   // slot to slot through the scratch register that holds nothing
                    bool busy = false;
                    foreach (j; 0 .. n) if (mv[j].d != NOREG && mv[j].s == (0x8000_0000 | TA)) { busy = true; break; }
                    const t = busy ? V31 : TA;
                    if (wideFp && isFloat(fty)) { ldReg(V30, sl - 0x100, fty); stReg(V30, d - 0x100, fty); }
                    else { ldReg(t, sl - 0x100, Ty.f64); stReg(t, d - 0x100, Ty.f64); }
                }
            }
            else if (sl >= 0x100) ldReg(d, sl - 0x100, fty);
            else if (d >= V0) { if (sl >= V0) fmovRR(d, sl); else fFromGp(d, sl, Ty.f64); }
            else if (sl >= V0) gpFromF(d, sl);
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
                const tmp = (sl < 0x100 && sl >= V0) || (sl >= 0x100 && wideFp && !(mv[k].s & 0x8000_0000) && isFloatVal(mv[k].s)) ? V31 : TA;
                if (sl >= 0x100) ldReg(tmp, sl - 0x100, Ty.f64);
                else if (sl >= V0) fmovRR(tmp, sl);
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

void jmpTo(uint blk) { fixups.push(Fix(code.n, thread(blk), 0)); w32(0x14000000); }

/// Jump to blk if jc holds. With blk == none the target is the place patchHere() is called at next.
__gshared uint patchAt = none;
void jcc(JC jc, uint blk)
{
    const fk = jc.kind >= 3 ? FixTest : FixCond;
    if (blk == none) patchAt = fixups.push(Fix(code.n, none, fk | FixLocal));
    else fixups.push(Fix(code.n, thread(blk), fk));
    if (jc.kind == 0) w32(0x54000000 | jc.cc);
    else if (jc.kind >= 3) w32((jc.kind == 3 ? 0x36000000 : 0x37000000) | ((jc.bit >> 5) << 31) | ((jc.bit & 31) << 19) | jc.reg);
    else w32(sf(jc.w) | (jc.kind == 1 ? 0x34000000 : 0x35000000) | jc.reg);
}
void patchHere() { fixups[patchAt].tgt = code.n; patchAt = none; }

void resolveJumps()
{
    foreach (ref f; fixups[])
    {
        const t = (f.kind & FixLocal) ? f.tgt : blockLabel[f.tgt];
        const d = (cast(int)t - cast(int)f.at) >> 2;
        uint* p = cast(uint*)(code.p + f.at);
        if (f.kind & FixTable) { *p = t - *p; continue; }   // a jump table entry: the offset from the table (which the entry holds)
        if (f.kind & FixTest)
        {
            if (d < -(1 << 13) || d >= (1 << 13)) { bail("branch range"); return; }
            *p |= (d & 0x3FFF) << 5;
        }
        else if (f.kind & FixCond)
        {
            if (d < -(1 << 18) || d >= (1 << 18)) { bail("branch range"); return; }
            *p |= (d & 0x7FFFF) << 5;
        }
        else
        {
            if (d < -(1 << 25) || d >= (1 << 25)) { bail("branch range"); return; }
            *p |= d & 0x3FF_FFFF;
        }
    }
}

/// The callee saved registers in use, in the order of their places after the frame record
uint savedRegs(ref ubyte[20] sv)
{
    uint n = 0;
    for (uint m = usedCallee; m; m &= m - 1) sv[n++] = cast(ubyte) bsf(m);
    for (uint m = usedCalleeF; m; m &= m - 1) sv[n++] = cast(ubyte)(V0 + bsf(m));
    return n;
}

void epilogue(bool ret = true)
{
    if (needRecord)
    {
        if (frameSize) w32(0x910003BF);                 // mov sp, x29
        ubyte[20] sv = void;
        const n = savedRegs(sv);
        for (uint k = 0; k < n; k += 2)
        {
            const o = 16 + 8 * k;
            if (k + 1 < n && (sv[k] >= V0) == (sv[k + 1] >= V0))
                w32((sv[k] >= V0 ? 0x6D400000 : 0xA9400000) | ((o / 8) << 15) | (R(sv[k + 1]) << 10) | (SP << 5) | R(sv[k]));
            else
            {
                ldst(true, 3, sv[k] >= V0, sv[k], Mem(SP, NOREG, 0, o));
                if (k + 1 < n) ldst(true, 3, sv[k + 1] >= V0, sv[k + 1], Mem(SP, NOREG, 0, o + 8));
            }
        }
        w32(0xA8C00000 | ((saveSize / 8) << 15) | (X30 << 10) | (SP << 5) | X29);       // ldp x29, x30, [sp], #saveSize
    }
    else if (frameSize) addImm(SP, SP, frameSize);
    if (ret) w32(0xD65F03C0);
}

/* Tail calls. A call that ends a block, whose result (if any) is what the function then
 * returns in the same register, takes the place of the frame of the function, unless
 * something in the frame may still be referred to: the address of something in it was
 * given away in a block the call can be reached from, or the call has arguments on the stack.
 */
__gshared Vec!ubyte tailTaint;
__gshared bool tailTaintDone;

private void computeTailTaint()
{
    tailTaintDone = true;
    import core.stdc.string : memset;
    tailTaint.setLen(B.n);
    memset(tailTaint.p, 0, B.n);
    static bool fa(uint v)
    {
        while (ins[v].op == Op.copy) v = ins[v].a;
        return ins[v].op == Op.frameaddr;
    }
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if (!(i.fl & Flive)) continue;
        bool t = false;
        switch (i.op)
        {
            case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg:
            case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap: case Op.callhi:
            case Op.load: case Op.memcpy:       // the address is only used to reach the memory
                break;
            case Op.phi: foreach (k; 0 .. i.b) if (fa(phiops[i.a + k])) t = true; break;
            case Op.call:
                for (uint k = 0; k < i.b; k += 2) if (fa(args[i.a + k])) t = true;
                if (!calls[i.c].sym && fa(calls[i.c].target)) t = true;
                break;
            case Op.store: t = fa(i.b); break;
            case Op.sel: t = fa(i.a) || fa(i.b) || fa(i.c); break;
            default:
                t = fa(i.a) || (hasB(i.op) && fa(i.b));
                break;
        }
        if (t) tailTaint[blockOf[v]] = 1;
    }
    for (bool changed = true; changed; )
    {
        changed = false;
        foreach (ri; 0 .. rpoList.n)
        {
            const b = rpoList[ri];
            if (tailTaint[b]) continue;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
                if (tailTaint[edges[e].from]) { tailTaint[b] = 1; changed = true; break; }
        }
    }
}

/// Returns: the call at the end of block bi that can be a tail call, or none
private uint tailCallOf(uint bi)
{
    import core.stdc.stdlib : getenv;
    __gshared int off = -1;
    if (off < 0) off = getenv("DMD_KERN_NOTAIL") !is null;
    if (off || maxOutArgs || bStart[bi] == bEnd[bi]) return none;
    auto blk = &B[bi];
    uint v = order[bEnd[bi] - 1];
    /* The result widened from the type it is returned as: the function called has done
     * that as well, as every function does for what it returns
     */
    uint ext = none;
    if ((ins[v].op == Op.sext || ins[v].op == Op.zext) && bEnd[bi] - bStart[bi] >= 2)
    {
        const w = order[bEnd[bi] - 2];
        uint a = ins[v].a;
        while (ins[a].op == Op.copy) a = ins[a].a;
        if (a != w || ins[w].ty > Ty.i32 || ins[v].c != (8u << ins[w].ty) || uses[w] != 1) return none;
        ext = v;
        v = w;
    }
    auto i = &ins[v];
    if (i.op != Op.call) return none;
    auto ci = &calls[i.c];
    if (ci.hfaN || ci.variadic) return none;
    auto rb = blk;
    uint c = ext != none ? ext : v;     // what must be returned
    if (blk.term == Term.jmp)
    {
        // through empty blocks to one that only returns; phis carry the value along
        uint from = bi, s = blk.s0;
        for (uint n = 0; ; n++)
        {
            rb = &B[s];
            if (n == 8) return none;
            foreach (q; bStart[s] .. bEnd[s]) if (ins[order[q]].op != Op.phi) return none;
            uint k = 0;
            for (uint e = rb.predHead; e != none; e = edges[e].next, k++) if (edges[e].from == from) break;
            for (uint ph = rb.phiHead; ph != none; ph = phiNext[ph])
            {
                if (ins[ph].op != Op.phi || !(ins[ph].fl & Flive)) continue;
                uint o = phiops[ins[ph].a + k];
                while (ins[o].op == Op.copy) o = ins[o].a;
                if (o == c) { c = ph; break; }
            }
            if (rb.term != Term.jmp) break;
            from = s; s = rb.s0;
        }
    }
    if (rb.term == Term.retv)
    {
        uint r = rb.cond;
        while (ins[r].op == Op.copy) r = ins[r].a;
        if (r != c) return none;
    }
    if (rb.term == Term.retv)
    {
        if (rb.retHfaN || rb.retHi != none || ci.reg2 != noReg || ci.reg1 != retReg1) return none;
    }
    else if (rb.term != Term.ret || ext != none)
        return none;
    if (!tailTaintDone) computeTailTaint();
    return tailTaint[bi] ? none : v;
}

private void emitTailCall(uint v)
{
    auto i = &ins[v];
    auto ci = &calls[i.c];
    if (!ci.sym) movRR(TB, gp(ci.target, TB));
    const m0 = moves.n;
    for (uint k = 0; k < i.b; k += 2) moves.push(Move(args[i.a + k + 1], args[i.a + k]));
    parallelMoves(m0);
    epilogue(false);
    if (ci.sym) { relocs.push(Reloc(code.n, ci.sym, 0)); w32(0x14000000); }     // b
    else w32(0xD61F0000 | (TB << 5));                                           // br x16
}

/// compare register r with the constant cv
void cmpConst(uint r, long cv)
{
    if (cv >= 0 && cv < 4096) w32(0xF100001F | (cast(uint)cv << 10) | (r << 5));
    else if (cv < 0 && cv > -4096) w32(0xB100001F | (cast(uint)-cv << 10) | (r << 5));
    else { movImm(TADDR, cv); w32(0xEB00001F | (TADDR << 16) | (r << 5)); }
}

/* The switch that ends block bi: a jump table when the case values are dense, otherwise a binary
 * search that ends in short compare chains. Edges with phi moves go through stubs.
 */
void emitSwitch(uint bi, uint next)
{
    auto blk = &B[bi];
    const r = gp(blk.cond, TB);
    const ncase = blk.s1 - 1;
    const dflt = swsucc[blk.s0];
    if (code.n + ncase * 48 + 8192 > code.cap) code.grow(code.n + ncase * 48 + 8192);
    // the cases in the order of their values
    swOrder.setLen(ncase);
    foreach (k; 0 .. ncase) swOrder[k] = blk.s0 + 1 + k;
    for (uint gap = ncase / 2; gap; gap /= 2)
        foreach (i; gap .. ncase)
        {
            const t = swOrder[i];
            uint j = i;
            for (; j >= gap && swval[swOrder[j - gap]] > swval[t]; j -= gap) swOrder[j] = swOrder[j - gap];
            swOrder[j] = t;
        }
    swDflt.n = 0;
    if (ncase >= 6)
    {
        const lo = swval[swOrder[0]], hi = swval[swOrder[ncase - 1]];
        const ulong range = cast(ulong)(hi - lo) + 1;
        if (hi > lo && range <= 3UL * ncase && range <= 2048)
        {   // jump table of offsets from its own start, right behind the dispatch
            uint idx = r;
            if (lo > 0 && lo < 4096) { idx = TADDR; w32(0xD1000000 | (cast(uint)lo << 10) | (r << 5) | TADDR); }
            else if (lo < 0 && lo > -4096) { idx = TADDR; w32(0x91000000 | (cast(uint)-lo << 10) | (r << 5) | TADDR); }
            else if (lo != 0) { idx = TADDR; movImm(TADDR, cast(ulong)-lo); w32(0x8B000000 | (r << 16) | (TADDR << 5) | TADDR); }
            w32(0xF100001F | (cast(uint)(range - 1) << 10) | (idx << 5));       // cmp idx, #range - 1
            swDflt.push(fixups.push(Fix(code.n, none, FixCond | FixLocal))); w32(0x54000008);   // b.hi default
            w32(0x10000000 | (4 << 5) | TIDX);                                  // adr x14, table
            w32(0xB8A07800 | (idx << 16) | (TIDX << 5) | TBASE);                // ldrsw x15, [x14, idx, lsl #2]
            w32(0x8B000000 | (TBASE << 16) | (TIDX << 5) | TIDX);               // add x14, x14, x15
            w32(0xD61F0000 | (TIDX << 5));                                      // br x14
            const table = code.n;
            if (code.n + range * 4 + 4096 > code.cap) code.grow(code.n + cast(uint)range * 4 + 4096);
            swStub.n = 0;
            uint k = 0;
            foreach (v; 0 .. cast(uint)range)
            {
                uint t = dflt;
                if (swval[swOrder[k]] == lo + v) { t = swsucc[swOrder[k]]; k++; }
                if (hasPhiMoves(bi, t)) { swStub.push(code.n); swStub.push(t); w32(0); }
                else { fixups.push(Fix(code.n, thread(t), FixTable)); w32(table); }
            }
            // the stubs with the moves; the entries of one target share one
            for (uint i = 0; i < swStub.n; i += 2)
            {
                const t = swStub[i + 1];
                if (t == none) continue;
                if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
                foreach (j; 0 .. swStub.n / 2) if (swStub[j * 2 + 1] == t && j * 2 != i)
                {
                    if (j * 2 > i) { *cast(int*)(code.p + swStub[j * 2]) = cast(int)(code.n - table); swStub[j * 2 + 1] = none; }
                }
                *cast(int*)(code.p + swStub[i]) = cast(int)(code.n - table);
                if (t == dflt) { foreach (f; swDflt[]) fixups[f].tgt = code.n; swDflt.n = 0; }
                phiMoves(bi, t);
                jmpTo(t);
            }
            if (swDflt.n)
            {
                if (hasPhiMoves(bi, dflt))
                {
                    foreach (f; swDflt[]) fixups[f].tgt = code.n;
                    phiMoves(bi, dflt);
                    jmpTo(dflt);
                }
                else foreach (f; swDflt[]) { fixups[f].tgt = thread(dflt); fixups[f].kind = FixCond; }
            }
            return;
        }
    }
    // the case whose target comes next, when it can end the last chain with a branch to the default
    bool inverted = false;
    const dfltMoves = hasPhiMoves(bi, dflt);
    bool flagsSet = false;     // the flags still hold the comparison with flagsVal
    long flagsVal;
    void caseBranch(long cv, uint cond, uint tgt, ubyte kind)
    {   // compare with a case value and branch on cond (0 eq, 1 ne); zero uses cbz/cbnz
        if (flagsSet && cv == flagsVal) { fixups.push(Fix(code.n, tgt, kind)); w32(0x54000000 | cond); }
        else if (cv == 0) { fixups.push(Fix(code.n, tgt, kind)); w32((cond ? 0xB5000000 : 0xB4000000) | r); }
        else { cmpConst(r, cv); fixups.push(Fix(code.n, tgt, kind)); w32(0x54000000 | cond); }
    }
    void search(uint lo, uint hi, bool last)
    {
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        if (hi - lo <= 4)
        {
            uint kn = none;
            if (last && !dfltMoves)
                foreach (k; lo .. hi) { const t = swsucc[swOrder[k]]; if (thread(t) == next && !hasPhiMoves(bi, t)) { kn = k; break; } }
            foreach (k; lo .. hi)
            {
                scope (exit) flagsSet = false;
                if (k == kn) continue;
                const t = swsucc[swOrder[k]];
                if (hasPhiMoves(bi, t))
                {   // branch on not equal over the moves and the jump
                    const fx = fixups.n;
                    caseBranch(swval[swOrder[k]], 1, none, FixCond | FixLocal);
                    phiMoves(bi, t);
                    jmpTo(t);
                    fixups[fx].tgt = code.n;
                }
                else caseBranch(swval[swOrder[k]], 0, thread(t), FixCond);
            }
            if (kn != none) { caseBranch(swval[swOrder[kn]], 1, thread(dflt), FixCond); inverted = true; return; }
            if (!last) { swDflt.push(fixups.push(Fix(code.n, none, FixLocal))); w32(0x14000000); }
            return;
        }
        const mid = (lo + hi) / 2;
        cmpConst(r, swval[swOrder[mid]]);
        const fx = fixups.push(Fix(code.n, none, FixCond | FixLocal)); w32(0x5400000B);    // b.lt
        flagsSet = true; flagsVal = swval[swOrder[mid]];
        search(mid, hi, false);
        flagsSet = false;
        fixups[fx].tgt = code.n;
        search(lo, mid, last);
    }
    search(0, ncase, true);
    if (!dfltMoves)
    {   // the chains jump straight to the default; when the last one ended in the next block, that is all
        foreach (f; swDflt[]) { fixups[f].tgt = thread(dflt); fixups[f].kind = 0; }
        swDflt.n = 0;
        if (inverted) return;
    }
    foreach (f; swDflt[]) fixups[f].tgt = code.n;
    phiMoves(bi, dflt);
    if (thread(dflt) != next) jmpTo(dflt);
}

/// Whether block b has no code and returns, a scalar value if any
bool emptyReturn(uint b)
{
    auto rb = &B[b];
    if (rb.term != Term.ret && (rb.term != Term.retv || rb.retHfaN || hfaForwarded(b))) return false;
    foreach (p; bStart[b] .. bEnd[b]) if (order[p] != none && ins[order[p]].op != Op.phi) return false;
    return true;
}

/// Return: the first one has the epilogue, the others jump to it when it is more than a few instructions
void leave()
{
    if (needRecord && (frameSize || usedCallee || usedCalleeF))
    {
        if (epilogueAt != none) { fixups.push(Fix(code.n, epilogueAt, FixLocal)); w32(0x14000000); return; }
        epilogueAt = code.n;
    }
    epilogue();
}

/// An instruction on 128-bit vectors of 4 lanes (see vec.d)
void emitVec(uint v)
{
    auto i = &ins[v];
    const two = i.ty == Ty.v2;                  // lanes of 64 bits
    const uint sz = two ? 0x400000 : 0;
    void bin(uint o, bool sized = true)
    {
        const d = dst(v);
        const a = fp(i.a, V30), b = fp(i.b, V31);
        w32(o | (sized ? sz : 0) | (R(b) << 16) | (R(a) << 5) | R(d));
        finish(v, d);
    }
    void un(uint o, bool sized = true)
    {
        const d = dst(v);
        w32(o | (sized ? sz : 0) | (R(fp(i.a, V30)) << 5) | R(d));
        finish(v, d);
    }
    switch (i.op)
    {
    case Op.load:
    {
        const d = dst(v);
        ldst(true, 4, true, d, addrMem(i.a, cast(int)i.c));
        finish(v, d); return;
    }
    case Op.store:
    {
        const s = fp(i.b, V30);
        ldst(false, 4, true, s, addrMem(i.a, cast(int)i.c));
        return;
    }
    case Op.fadd: bin(0x4E20D400); return;
    case Op.fsub: bin(0x4EA0D400); return;
    case Op.fmul: bin(0x6E20DC00); return;
    case Op.fdiv: bin(0x6E20FC00); return;
    case Op.add: bin(0x4EA08400); return;
    case Op.sub: bin(0x6EA08400); return;
    case Op.mul: bin(0x4EA09C00); return;
    case Op.and: bin(0x4E201C00, false); return;
    case Op.or: bin(0x4EA01C00, false); return;
    case Op.xor: bin(0x6E201C00, false); return;
    case Op.neg: un(0x6EA0B800); return;
    case Op.not_: un(0x6E205800, false); return;
    case Op.shl: un(0x4F005400 | ((two ? 64 : 32) + i.c) << 16, false); return;
    case Op.shr: un(0x6F000400 | ((two ? 128 : 64) - i.c) << 16, false); return;
    case Op.sar: un(0x4F000400 | ((two ? 128 : 64) - i.c) << 16, false); return;
    case Op.sext: un(0x0F20A400, false); return;                        // sxtl vd.2d, vn.2s
    case Op.zext: un(0x2F20A400, false); return;                        // uxtl
    case Op.vcmp:
    {
        const d = dst(v);
        const a = fp(i.a, V30), b = fp(i.b, V31);
        uint o; bool swap = false, inv = false;
        final switch (cast(Cond)i.c)
        {
            case Cond.eq: o = 0x6EA08C00; break;
            case Cond.ne: o = 0x6EA08C00; inv = true; break;
            case Cond.gt: o = 0x4EA03400; break;
            case Cond.lt: o = 0x4EA03400; swap = true; break;
            case Cond.ge: o = 0x4EA03C00; break;
            case Cond.le: o = 0x4EA03C00; swap = true; break;
            case Cond.ugt: o = 0x6EA03400; break;
            case Cond.ult: o = 0x6EA03400; swap = true; break;
            case Cond.uge: o = 0x6EA03C00; break;
            case Cond.ule: o = 0x6EA03C00; swap = true; break;
        }
        w32(o | sz | (R(swap ? a : b) << 16) | (R(swap ? b : a) << 5) | R(d));
        if (inv) w32(0x6E205800 | (R(d) << 5) | R(d));                  // mvn
        finish(v, d); return;
    }
    case Op.vfcmp:
    {
        const d = dst(v);
        const a = fp(i.a, V30), b = fp(i.b, V31);
        uint o; bool swap = false, inv = (i.c & condNeg) != 0;
        switch (cast(Cond)(i.c & 15))
        {
            case Cond.eq: o = 0x4E20E400; break;
            case Cond.ne: o = 0x4E20E400; inv = !inv; break;
            case Cond.gt: o = 0x6EA0E400; break;
            case Cond.lt: o = 0x6EA0E400; swap = true; break;
            case Cond.ge: o = 0x6E20E400; break;
            case Cond.le: o = 0x6E20E400; swap = true; break;
            default: assert(0);
        }
        w32(o | sz | (R(swap ? a : b) << 16) | (R(swap ? b : a) << 5) | R(d));
        if (inv) w32(0x6E205800 | (R(d) << 5) | R(d));
        finish(v, d); return;
    }
    case Op.sel:
    {
        const c = fp(i.c, V30);
        const d = dst(v);
        // the mask is overwritten: in the scratch register, which leaves the other for one of the values
        fmovRR(V30, c);
        if (regOf[i.a] == NOREG && regOf[i.b] == NOREG)
        {   // both in the frame: b first, then the lanes of a over it
            const b = fp(i.b, V31);
            w32(0x4E601C00 | (R(V30) << 16) | (R(b) << 5) | R(V31));            // bic v31, b, mask
            const uint t = d != V30 ? d : V30;
            if (t == V30)
            {   // (nothing else to spare: the mask is not needed after the and)
                stSlot(V31, slotOf[v]);
                w32(0x4E201C00 | (R(V30) << 16) | (R(fp(i.a, V31)) << 5) | R(V30));
                ldSlot(V31, slotOf[v]);
            }
            else w32(0x4E201C00 | (R(V30) << 16) | (R(fp(i.a, d)) << 5) | R(d));
            w32(0x4EA01C00 | (R(V31) << 16) | (R(t) << 5) | R(d));
            finish(v, d); return;
        }
        const a = fp(i.a, V31), b = fp(i.b, V31);
        w32(0x6E601C00 | (R(b) << 16) | (R(a) << 5) | R(V30));                  // bsl v30, a, b
        fmovRR(d, V30);
        finish(v, d); return;
    }
    case Op.fneg: un(0x6EA0F800); return;
    case Op.fabs: un(0x4EA0F800); return;
    case Op.fsqrt: un(0x6EA1F800); return;
    case Op.cvtff: un(two ? 0x0E617800 : 0x0E616800, false); return;    // fcvtl, fcvtn
    case Op.i2f:
        if (two && i.c == 32)
        {   // widened first
            const d = dst(v); const a = fp(i.a, V30);
            w32(0x0F20A400 | (R(a) << 5) | R(d));
            w32(0x4E61D800 | (R(d) << 5) | R(d));
            finish(v, d); return;
        }
        un(0x4E21D800); return;                                         // scvtf
    case Op.f2i:
        if (!(i.c & 1))
        {   // from doubles: to 64 bits, then narrowed with saturation, as the conversion to 32 bits does it
            const d = dst(v); const a = fp(i.a, V30);
            w32(((i.c & 2) ? 0x4E61B800 : 0x4EE1B800) | (R(a) << 5) | R(d));
            w32(0x0EA14800 | (R(d) << 5) | R(d));                       // sqxtn
            finish(v, d); return;
        }
        un((i.c & 2) ? 0x4E21B800 : 0x4EA1B800, false); return;         // fcvtms, fcvtzs
    case Op.vdup:
    {
        const d = dst(v);
        const x = i.a;
        if (isConst(x))
        {
            const ulong bits = two ? constVal(x) : cast(uint)constVal(x);
            const imm = ins[x].ty == Ty.f32 || ins[x].ty == Ty.f64 ? fmovImm8(bits, ins[x].ty) : -1;
            if (bits == 0) w32(0x4F000400 | R(d));                                                     // movi vd.4s, #0
            else if (!two && bits < 256) w32(0x4F000400 | (cast(uint)(bits >> 5) << 16) | ((cast(uint)bits & 31) << 5) | R(d));   // movi vd.4s, #bits
            else if (imm >= 0) w32((two ? 0x6F00F400 : 0x4F00F400) | ((imm >> 5) << 16) | ((imm & 31) << 5) | R(d));       // fmov vd.4s, #imm
            else { movImm(TA, bits); w32((two ? 0x4E080C00 : 0x4E040C00) | (TA << 5) | R(d)); }         // dup vd.4s, w
        }
        else if (isFloatVal(x)) { const r = fp(x, V30); w32((two ? 0x4E080400 : 0x4E040400) | (R(r) << 5) | R(d)); }      // dup vd.4s, vn.s[0]
        else { const r = gp(x, TA); w32((two ? 0x4E080C00 : 0x4E040C00) | (r << 5) | R(d)); }
        finish(v, d); return;
    }
    case Op.viota:
    {
        const a = fp(i.a, V30);
        movImm(TA, two ? 0 : 0x1_0000_0000);
        w32(0x9E670000 | (TA << 5) | R(V31));                           // fmov d31, x
        movImm(TA, two ? 1 : 0x3_0000_0002);
        w32(0x4E181C00 | (TA << 5) | R(V31));                           // mov v31.d[1], x
        const d = dst(v);
        w32(0x4EA08400 | sz | (R(V31) << 16) | (R(a) << 5) | R(d));
        finish(v, d); return;
    }
    default: assert(0);
    }
}

void emitIns(uint v)
{
    auto i = &ins[v];
    const ty = i.ty;
    if (isVec(ty) && i.op != Op.phi) { emitVec(v); return; }
    if (i.op == Op.vlane)
    {   // lane c of a vector whose lanes are as wide as the result
        const a = fp(i.a, V30);
        const d = dst(v);
        const wide = tyBytes(ty) == 8;
        const imm5 = wide ? (i.c << 4) | 8 : (i.c << 3) | 4;
        if (!isFloat(ty)) w32((wide ? 0x4E003C00 : 0x0E003C00) | (imm5 << 16) | (R(a) << 5) | d);       // umov
        else if (i.c) w32(0x5E000400 | (imm5 << 16) | (R(a) << 5) | R(d));                              // mov sd, vn.s[c]
        else fmovRR(d, a);
        finish(v, d); return;
    }
    const w = ty == Ty.i64;
    const dbl = ty == Ty.f64 ? 0x400000 : 0;
    switch (i.op)
    {
    case Op.param: case Op.phi: case Op.konst: case Op.globaddr: return;
    case Op.ehreg: resultFrom(v, i.c); return;
    case Op.kreg:
    {
        const d = dst(v);
        if (d >= V0)
        {
            fConst(d, constVal(v), ty);
        }
        else movImm(d, constVal(v));
        finish(v, d);
        return;
    }
    case Op.greg:
    {
        const d = dst(v);
        symAddr(d, symOf(*i), cast(int)i.a);
        finish(v, d);
        return;
    }
    case Op.add: case Op.sub: case Op.and: case Op.or: case Op.xor:
    {
        static immutable uint[6] opcRR = [0x0B000000, 0x4B000000, 0, 0x0A000000, 0x2A000000, 0x4A000000];
        const k = i.op - Op.add;
        const d = dst(v);
        if (i.op == Op.add || i.op == Op.sub)
        {   // multiply-add: madd d = m.a * m.b + o, msub d = o - m.a * m.b
            const mb = ins[i.b].op == Op.mul && (ins[i.b].fl & Ffused);
            const ma = !mb && i.op == Op.add && ins[i.a].op == Op.mul && (ins[i.a].fl & Ffused);
            if (mb || ma)
            {
                const m = mb ? i.b : i.a, o = mb ? i.a : i.b;
                const x = gp(ins[m].a, TA), y = gp(ins[m].b, TB), z = gp(o, TIDX);
                w32(sf(w) | (i.op == Op.add ? 0x1B000000 : 0x1B008000) | (y << 16) | (z << 10) | (x << 5) | d);
                finish(v, d); return;
            }
            const sb = ins[i.b].op == Op.shl && (ins[i.b].fl & Ffused);
            const sa = !sb && i.op == Op.add && ins[i.a].op == Op.shl && (ins[i.a].fl & Ffused);
            if (sb || sa)
            {   // with a shifted register: d = o + (x << n), d = o - (x << n)
                const m = sb ? i.b : i.a, o = sb ? i.a : i.b;
                const x = gp(ins[m].a, TA), z = gp(o, TIDX);
                const n = cast(uint)constVal(ins[m].b);
                w32(sf(w) | (i.op == Op.add ? 0x0B000000 : 0x4B000000) | (x << 16) | (n << 10) | (z << 5) | d);
                finish(v, d); return;
            }
        }
        const a = gp(i.a, TA);
        if (isConst(i.b))
        {
            const c = sconstVal(i.b);
            if (i.op == Op.add || i.op == Op.sub)
            {
                const ac = i.op == Op.add ? c : -c;
                if (ac > -(1 << 24) && ac < (1 << 24)) { addImm(d, a, ac, w); finish(v, d); return; }
            }
            else if (logImm(i.op == Op.and ? 0 : i.op == Op.or ? 1 : 2, w, d, a, cast(ulong)c)) { finish(v, d); return; }
        }
        const b = gp(i.b, TB);
        w32(sf(w) | opcRR[k] | (b << 16) | (a << 5) | d);
        finish(v, d); return;
    }
    case Op.umulh: case Op.smulh:
    {
        const d = dst(v);
        const a = gp(i.a, TA), b = gp(i.b, TB);
        w32((i.op == Op.umulh ? 0x9BC07C00 : 0x9B407C00) | (b << 16) | (a << 5) | d);
        finish(v, d); return;
    }
    case Op.mul:
    {
        const d = dst(v);
        const a = gp(i.a, TA), b = gp(i.b, TB);
        w32(sf(w) | 0x1B007C00 | (b << 16) | (a << 5) | d);
        finish(v, d); return;
    }
    case Op.shl: case Op.shr: case Op.sar: case Op.rol: case Op.ror:
    {
        const d = dst(v);
        const a = gp(i.a, TA);
        const size = w ? 64 : 32;
        if (isConst(i.b))
        {
            const c = cast(uint)constVal(i.b) & (size - 1);
            const wn = w ? 0x8040_0000 : 0;         // sf and N
            if (c == 0) movRR(d, a, w);
            else if (i.op == Op.shl) w32(wn | 0x53000000 | ((size - c) << 16) | ((size - 1 - c) << 10) | (a << 5) | d);
            else if (i.op == Op.shr) w32(wn | 0x53000000 | (c << 16) | ((size - 1) << 10) | (a << 5) | d);
            else if (i.op == Op.sar) w32(wn | 0x13000000 | (c << 16) | ((size - 1) << 10) | (a << 5) | d);
            else w32(wn | 0x13800000 | (a << 16) | ((i.op == Op.ror ? c : size - c) << 10) | (a << 5) | d);
            finish(v, d); return;
        }
        uint b = gp(i.b, TB);
        if (i.op == Op.rol) { w32(0x4B0003E0 | (b << 16) | TB); b = TB; }      // rotate right by the negated count
        const opc = i.op == Op.shl ? 0x1AC02000 : i.op == Op.shr ? 0x1AC02400 : i.op == Op.sar ? 0x1AC02800 : 0x1AC02C00;
        w32(sf(w) | opc | (b << 16) | (a << 5) | d);
        finish(v, d); return;
    }
    case Op.neg: case Op.not_:
    {
        const d = dst(v); const a = gp(i.a, TA);
        w32(sf(w) | (i.op == Op.neg ? 0x4B0003E0 : 0x2A2003E0) | (a << 16) | d);
        finish(v, d); return;
    }
    case Op.bswap:
    {
        const d = dst(v); const a = gp(i.a, TA);
        w32((w ? 0xDAC00C00 : 0x5AC00800) | (a << 5) | d);
        finish(v, d); return;
    }
    case Op.bsf: case Op.bsr:
    {
        const d = dst(v); uint a = gp(i.a, TA);
        if (i.op == Op.bsf) { w32(sf(w) | 0x5AC00000 | (a << 5) | TA); a = TA; }       // rbit
        w32(sf(w) | 0x5AC01000 | (a << 5) | d);                                         // clz
        if (i.op == Op.bsr) logImm(2, w, d, d, w ? 63 : 31);
        finish(v, d); return;
    }
    case Op.sext: case Op.zext:
    {
        const d = dst(v); const a = gp(i.a, TA);
        const sx = i.op == Op.sext;
        if (i.c == 32) w32(sx ? 0x93407C00 | (a << 5) | d : 0x2A0003E0 | (a << 16) | d);
        else
        {
            const imms = i.c == 16 ? 15 : 7;
            w32((sx ? (w ? 0x93400000 : 0x13000000) : 0x53000000) | (imms << 10) | (a << 5) | d);
        }
        finish(v, d); return;
    }
    case Op.cmp: case Op.fcmp:
    {
        const jc = emitCmp(v, false);
        const d = dst(v);
        w32(0x1A9F07E0 | ((jc.cc ^ 1) << 12) | d);         // cset
        finish(v, d); return;
    }
    case Op.sel:
    {
        // the flags first: making the operands does not change them
        uint cc;
        if ((ins[i.c].op == Op.cmp || ins[i.c].op == Op.fcmp) && (ins[i.c].fl & Ffused)) cc = emitCmp(i.c, false).cc;
        else
        {
            const r = gp(i.c, TA);
            w32(sf(ins[i.c].ty == Ty.i64) | 0x7100001F | (r << 5));     // cmp r, #0
            cc = 1;                                                     // ne
        }
        const d = dst(v);
        if (isFloat(ty))
        {
            const a = fp(i.a, V30), b = fp(i.b, V31);
            w32(0x1E200C00 | dbl | (R(b) << 16) | (cc << 12) | (R(a) << 5) | R(d));     // fcsel
        }
        else
        {
            const a = isConst(i.a) && constVal(i.a) == 0 ? ZR : gp(i.a, TA);
            const b = isConst(i.b) && constVal(i.b) == 0 ? ZR : gp(i.b, TB);
            w32(sf(w) | 0x1A800000 | (b << 16) | (cc << 12) | (a << 5) | d);           // csel
        }
        finish(v, d); return;
    }
    case Op.sdiv: case Op.udiv: case Op.smod: case Op.umod:
    {
        const d = dst(v);
        const a = gp(i.a, TA), b = gp(i.b, TB);
        const dv = sf(w) | (i.op == Op.sdiv || i.op == Op.smod ? 0x1AC00C00 : 0x1AC00800);
        if (i.op == Op.sdiv || i.op == Op.udiv) w32(dv | (b << 16) | (a << 5) | d);
        else
        {
            w32(dv | (b << 16) | (a << 5) | TADDR);
            w32(sf(w) | 0x1B008000 | (b << 16) | (a << 10) | (TADDR << 5) | d);        // msub: a - quotient * b
        }
        finish(v, d); return;
    }
    case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
    {
        static immutable uint[4] opc = [0x1E202800, 0x1E203800, 0x1E200800, 0x1E201800];
        const d = dst(v);
        const a = fp(i.a, V30), b = fp(i.b, V31);
        w32(opc[i.op - Op.fadd] | dbl | (R(b) << 16) | (R(a) << 5) | R(d));
        finish(v, d); return;
    }
    case Op.fneg: case Op.fabs: case Op.fsqrt:
    {
        const d = dst(v); const a = fp(i.a, V30);
        w32((i.op == Op.fneg ? 0x1E214000 : i.op == Op.fabs ? 0x1E20C000 : 0x1E21C000) | dbl | (R(a) << 5) | R(d));
        finish(v, d); return;
    }
    case Op.flow: case Op.fhigh:
    {   // the low or high half of an integer as a float
        const d = dst(v); uint a = gp(i.a, TA);
        if (i.op == Op.fhigh) { w32(0xD360FC00 | (a << 5) | TA); a = TA; }      // lsr ta, a, #32
        w32(0x1E270000 | (a << 5) | R(d));                                      // fmov sd, wa
        finish(v, d); return;
    }
    case Op.ipair:
    {
        const d = dst(v);
        uint a, b;
        if (isFloatVal(i.b)) { b = TB; w32(0x1E260000 | (R(fp(i.b, V31)) << 5) | TB); } else b = gp(i.b, TB);
        if (isFloatVal(i.a)) { a = TA; w32(0x1E260000 | (R(fp(i.a, V30)) << 5) | TA); }     // fmov wa, sa
        else { a = gp(i.a, TA); }
        w32(0x2A0003E0 | (a << 16) | TA);                                       // mov wta, wa
        w32(0xAA008000 | (b << 16) | (TA << 5) | d);                            // orr d, ta, b, lsl #32
        finish(v, d); return;
    }
    case Op.cvtff:
    {
        const d = dst(v); const a = fp(i.a, V30);
        w32((ins[i.a].ty == Ty.f32 ? 0x1E22C000 : 0x1E624000) | (R(a) << 5) | R(d));
        finish(v, d); return;
    }
    case Op.i2f:
    {
        const d = dst(v); const a = gp(i.a, TA);
        w32(sf(i.c == 64) | 0x1E220000 | dbl | (a << 5) | R(d));
        finish(v, d); return;
    }
    case Op.u2f:
    {
        const d = dst(v); const a = gp(i.a, TA);
        w32(0x9E230000 | dbl | (a << 5) | R(d));
        finish(v, d); return;
    }
    case Op.f2i:
    {
        const d = dst(v); const a = fp(i.a, V30);
        w32(sf(w) | ((i.c & 2) ? 0x1E300000 : 0x1E380000) | ((i.c & 1) ? 0 : 0x400000) | (R(a) << 5) | d);   // fcvtzs, or fcvtms
        finish(v, d); return;
    }
    case Op.f2u:
    {
        const d = dst(v); const a = fp(i.a, V30);
        w32(0x9E390000 | (i.c ? 0 : 0x400000) | (R(a) << 5) | d);
        finish(v, d); return;
    }
    case Op.load:
    {
        const d = dst(v);
        ldst(true, szlogOf(ty), isFloat(ty), d, addrMem(i.a, cast(int)i.c));
        finish(v, d); return;
    }
    case Op.store:
    {
        const val = i.b;
        uint s;
        bool flt = false;
        if (isConst(val)) s = constVal(val) == 0 ? ZR : gp(val, TA);
        else if (isFloat(ty)) { s = fp(val, V30); flt = true; }
        else s = gp(val, TA);
        ldst(false, szlogOf(ty), flt, s, addrMem(i.a, cast(int)i.c));
        return;
    }
    case Op.call:
    {
        auto ci = &calls[i.c];
        if (!ci.sym) movRR(TB, gp(ci.target, TB));
        const m0 = moves.n;
        for (uint k = 0; k < i.b; k += 2) moves.push(Move(args[i.a + k + 1], args[i.a + k]));
        parallelMoves(m0);
        if (ci.sym) { relocs.push(Reloc(code.n, ci.sym, 0)); w32(0x94000000); }
        else w32(0xD63F0000 | (TB << 5));               // blr x16
        // keep the second result from the move of the first
        if (ci.reg2 != noReg) { if (ci.reg2 >= V0) fmovRR(V31, ci.reg2); else movRR(TB, ci.reg2); }
        if (ty != Ty.none) resultFrom(v, ci.reg1);
        if (ci.hfaN && frameObjs[ci.hfaObj].offset >= 0)
            foreach (k; 0 .. ci.hfaN)
                ldst(false, ci.hfaEsz == 4 ? 2 : 3, true, V0 + k, frameMem(ci.hfaObj, k * ci.hfaEsz));
        return;
    }
    case Op.callhi: resultFrom(v, i.c >= V0 ? V31 : TB); return;
    case Op.tlsaddr:
        // the thunk of the descriptor gives the address in x0, and changes x16, x17 and x30 besides
        symAddr(X0, symOf(*i), 0, true);
        w32(0xF9400000 | (X0 << 5) | TB);               // ldr x16, [x0]
        w32(0xD63F0000 | (TB << 5));                    // blr x16
        resultFrom(v, X0);
        return;
    case Op.memcpy:
    {
        const s = gp(i.b, TBASE), d = gp(i.a, TIDX);
        uint o = 0;
        for (; o + 16 <= i.c; o += 16)
        {
            w32(0xA9400000 | ((o / 8) << 15) | (TB << 10) | (s << 5) | TA);     // ldp x17, x16, [s, #o]
            w32(0xA9000000 | ((o / 8) << 15) | (TB << 10) | (d << 5) | TA);     // stp x17, x16, [d, #o]
        }
        foreach_reverse (sz; 0 .. 4)
            for (; o + (1 << sz) <= i.c; o += 1 << sz)
            {
                ldst(true, sz, false, TA, Mem(cast(ubyte)s, NOREG, 0, o));
                ldst(false, sz, false, TA, Mem(cast(ubyte)d, NOREG, 0, o));
            }
        return;
    }
    case Op.trap: w32(0xD4200020); return;
    default: bail("instruction"); return;
    }
}

/// Emit the machine code of the current function into `code`
void emit()
{
    // frame: outgoing stack arguments, locals that live in memory, spill slots
    uint off = (maxOutArgs + 7) & ~7;
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if (i.op == Op.frameaddr && (i.fl & Flive) && i.c != outObj && !frameObjs[i.c].stackParam) frameObjs[i.c].offset = -2;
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
        off = (off + al - 1) & ~(al - 1);
        fo.offset = off;
        off += (fo.size + 7) & ~7;
        if (!fo.size) off += 8;
    }
    spillBase = off;
    off += nSpill * (wideFp ? 16 : 8);
    frameSize = (off + 15) & ~15;
    ubyte[20] sv = void;
    const nsave = savedRegs(sv);
    needRecord = hasCalls || nsave;
    saveSize = needRecord ? (16 + 8 * nsave + 15) & ~15 : 0;
    // nested functions find the variables by the differences of their offsets
    const long anchor = frameAnchor != none && frameObjs[frameAnchor].offset >= 0 ? frameObjs[frameAnchor].offset : 0;
    foreach (s; 0 .. nsym)
    {
        auto fo = &frameObjs[s];
        if (!fo.local || fo.offset < 0) continue;
        globsym[s].Soffset = (fo.stackParam ? frameSize + saveSize + fo.offset : fo.offset) - anchor;
    }
    frameAnchorOff = anchor;
    debugLocs();
    lineRecs.n = 0; lastLine = 0; endLine = 0;
    code.n = 0; relocs.n = 0; fixups.n = 0; moves.n = 0; cfas.n = 0; ehSites.n = 0; patchAt = none; epilogueAt = none;
    tailTaintDone = false;
    if (code.cap < 4096) code.grow(4096);
    if (needRecord)
    {
        w32(0xA9800000 | (((-cast(int)saveSize / 8) & 0x7F) << 15) | (X30 << 10) | (SP << 5) | X29);    // stp x29, x30, [sp, #-saveSize]!
        cfas.push(Cfa(code.n, 0, SP, saveSize));
        cfas.push(Cfa(code.n, 1, X29, -cast(int)saveSize));
        cfas.push(Cfa(code.n, 1, X30, -cast(int)saveSize + 8));
        w32(0x910003FD);                                                                                // mov x29, sp
        cfas.push(Cfa(code.n, 0, X29, saveSize));
        for (uint k = 0; k < nsave; k += 2)
        {
            const o = 16 + 8 * k;
            const pair = k + 1 < nsave && (sv[k] >= V0) == (sv[k + 1] >= V0);
            if (pair)
                w32((sv[k] >= V0 ? 0x6D000000 : 0xA9000000) | ((o / 8) << 15) | (R(sv[k + 1]) << 10) | (SP << 5) | R(sv[k]));
            else
            {
                ldst(false, 3, sv[k] >= V0, sv[k], Mem(SP, NOREG, 0, o));
                if (k + 1 < nsave) ldst(false, 3, sv[k + 1] >= V0, sv[k + 1], Mem(SP, NOREG, 0, o + 8));
            }
            cfas.push(Cfa(code.n, 1, sv[k], cast(int)o - cast(int)saveSize));
            if (k + 1 < nsave) cfas.push(Cfa(code.n, 1, sv[k + 1], cast(int)o + 8 - cast(int)saveSize));
        }
        if (frameSize) addImm(SP, SP, -cast(long)frameSize);
    }
    else if (frameSize)
    {
        addImm(SP, SP, -cast(long)frameSize);
        cfas.push(Cfa(code.n, 0, SP, frameSize));
    }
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
            if (ins[v].op == Op.param && (ins[v].fl & Flive) && homeOf[v] >= 0 && regOf[v] != NOREG) stSlot(regOf[v], homeOf[v]);
    }
    blockLabel.setLen(B.n);
    findTrampolines();
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        blockLabel[bi] = code.n;
        if (bi != entry && isTrampoline(bi)) continue;
        const tail = tailCallOf(bi);
        foreach (p; bStart[bi] .. bEnd[bi])
        {
            if (code.n + 512 > code.cap) code.grow(code.n + 512);
            noteLine(order[p], code.n);
            if (order[p] == tail) { emitTailCall(tail); break; }
            emitIns(order[p]);
            if (reloadVals.n) afterIns(order[p], p);
        }
        if (bailed) return;
        if (tail != none) continue;
        uint next = none;
        foreach (rj; ri + 1 .. rpoList.n) if (!isTrampoline(rpoList[rj])) { next = rpoList[rj]; break; }
        final switch (blk.term)
        {
            case Term.none: case Term.exit: w32(0xD4200020); break;
            case Term.ret: noteEndLine(code.n); leave(); break;
            case Term.retv:
            {
                if (hfaForwarded(bi))
                {   // the stored values go straight to the floating point registers
                    const m0 = moves.n;
                    foreach (k; 0 .. blk.retHfaN) moves.push(Move(V0 + k, hfaRetVal[bi * 4 + k]));
                    parallelMoves(m0);
                    noteEndLine(code.n);
                    leave();
                    break;
                }
                if (blk.retHfaN)
                {   // floating point registers from memory
                    const esz = blk.retHfaEsz;
                    Mem m = addrMem(blk.cond, 0);
                    foreach (k; 0 .. blk.retHfaN)
                    {
                        Mem mk = m; mk.disp += k * esz;
                        ldst(true, esz == 4 ? 2 : 3, true, V0 + k, mk);
                    }
                    noteEndLine(code.n);
                    leave();
                    break;
                }
                const m0 = moves.n;
                moves.push(Move(retReg1, blk.cond));
                if (blk.retHi != none && retReg2 != noReg) moves.push(Move(retReg2, blk.retHi));
                parallelMoves(m0);
                noteEndLine(code.n);
                leave();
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
                if (emptyReturn(h))
                {   // a jump to a block that only returns: return here
                    auto rb = &B[h];
                    if (rb.term == Term.retv)
                    {
                        const m0 = moves.n;
                        moves.push(Move(retReg1, rb.cond));
                        if (rb.retHi != none && retReg2 != noReg) moves.push(Move(retReg2, rb.retHi));
                        parallelMoves(m0);
                    }
                    noteEndLine(code.n);
                    leave();
                    break;
                }
                // loop rotation: a jump to a block that only tests and branches gets a copy of the test
                auto hb = &B[h];
                if (hb.term == Term.br && (ins[hb.cond].fl & Ffused) && ins[hb.cond].op == Op.cmp && testOnly(h)
                    && !hasPhiMoves(h, hb.s0) && !hasPhiMoves(h, hb.s1))
                {
                    const jc = emitCmp(hb.cond, true);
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
                if (ins[c].op == Op.and && (ins[c].fl & Ffused))
                {   // one bit: tbnz, or tst and b.ne
                    const w = ins[c].ty == Ty.i64;
                    const ulong m = w ? constVal(ins[c].b) : cast(uint)constVal(ins[c].b);
                    if (useTbz) { ubyte bit; const x = bitOf(c, bit); jc = JC(4, 0, cast(ubyte)x, w, bit); }
                    else { logImm(3, w, ZR, gp(ins[c].a, TA), m); jc = JC(0, 1); }
                }
                else if (ins[c].fl & Ffused) jc = emitCmp(c, true);
                else jc = JC(2, 0, cast(ubyte)gp(c, TA), false);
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
                    const at = patchAt;
                    phiMoves(bi, blk.s1);
                    jmpTo(blk.s1);
                    patchAt = at;
                    patchHere();
                    phiMoves(bi, blk.s0);
                    if (thread(blk.s0) != next) jmpTo(blk.s0);
                }
                break;
            }
            case Term.sw:
            {
                emitSwitch(bi, next);
                break;
            }
        }
    }
    /* The moves on the way from a throwing call to a handler. The unwinder leaves its values in x0 and x1,
     * which the moves may need: the handler reads them from x14 and x15
     */
    ehStub.setLen(B.n);
    foreach (b; 0 .. B.n) ehStub[b] = none;
    stubs.n = 0;
    foreach (ref es; ehSites[])
    {
        if (code.n + 4096 > code.cap) code.grow(code.n + 4096);
        const mv = hasPhiMoves(es.blk, es.handler);
        if (!mv && ehStub[es.handler] != none) { es.lpad = ehStub[es.handler]; continue; }
        es.lpad = code.n;
        if (!mv) ehStub[es.handler] = code.n;
        const nr = relocs.n, nf = fixups.n;
        movRR(TIDX, X0); movRR(TBASE, X1);
        if (mv) phiMoves(es.blk, es.handler);
        if (mv && nr == relocs.n && nf == fixups.n)
        {   // the same moves as an earlier landing pad of this handler?
            const len = code.n - es.lpad;
            bool same = false;
            for (uint k = 0; k + 3 <= stubs.n; k += 3)
            {
                if (stubs[k] != es.handler || stubs[k + 2] != len) continue;
                import core.stdc.string : memcmp;
                if (memcmp(code.p + stubs[k + 1], code.p + es.lpad, len) == 0) { code.n = es.lpad; es.lpad = stubs[k + 1]; same = true; break; }
            }
            if (same) continue;
            stubs.push(es.handler); stubs.push(es.lpad); stubs.push(len);
        }
        jmpTo(es.handler);
    }
    resolveJumps();
}

/// Allocate registers and generate the code of the function in SSA form into this module's buffer
/* A constant that takes several instructions to make, or the address of a global, that is used
 * more than once is made once, in a register, in the block that dominates its uses.
 */
void keepConstants()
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
        if (!(i.fl & Flive) || !uses[v]) continue;
        if (uses[v] < 2)
        {
            if (i.op == Op.globaddr || (i.op == Op.konst && constVal(v) > 0xFFFF)) { ncd[v] = none - 1; inLoopOnly[v] = 1; any = true; }
            continue;
        }
        if (i.op == Op.globaddr) { ncd[v] = none - 1; any = true; }
        else if (i.op == Op.konst)
        {
            const n0 = code.n;
            movImm(0, constVal(v));
            uint cost = cast(uint)(code.n - n0) / 4;
            code.n = n0;
            if (i.ty == Ty.f32 || i.ty == Ty.f64) cost = constVal(v) ? cost + 1 : 0;
            if (cost >= 2 && (uses[v] - 1) * cost >= threshold) { ncd[v] = none - 1; any = true; }
            else if (cost >= 2) { ncd[v] = none - 1; inLoopOnly[v] = 1; any = true; }
        }
    }
    if (!any) return;
    void use(uint v, uint b)
    {
        if (ncd[v] == none) return;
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
            case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap: break;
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
            case Op.load: use(i.a, bi); break;
            case Op.sel: use(i.a, bi); use(i.b, bi); use(i.c, bi); break;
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
        if (target >= none - 1) continue;
        // out of the loops it is used in
        bool lifted = false;
        for (uint L = B[target].loop; L != none && preheader[L] != none; L = B[target].loop) { target = preheader[L]; lifted = true; }
        if (inLoopOnly[v] && !lifted) continue;
        auto i = &ins[v];
        i.op = i.op == Op.konst ? Op.kreg : Op.greg;
        i.fl |= Fhoisted; blockOf[v] = target; hoistNext[v] = none;
        if (B[target].hoistTail == none) B[target].hoistHead = v; else hoistNext[B[target].hoistTail] = v;
        B[target].hoistTail = v;
    }
}

public void a64Generate(Symbol* sfunc)
{
    gpCallerSaved = a64CallerSaved; gpCalleeSaved = a64CalleeSaved;
    fpCallerSaved = a64FpCallerSaved; fpCalleeSaved = a64FpCalleeSaved;
    gpReloadOk = a64CallerSaved & ~3u; fpReloadOk = a64FpCallerSaved & ~0xFu;    // (not x0, x1, v0..v3: call results)
    fuseLoads = false;
    fuseIndexOffs = false;
    fuseTests = true; fuseBits = true;
    { import core.stdc.stdlib : getenv; fuseExtIndex = !getenv("DMD_KERN_NOEXTIDX"); }
    { import core.stdc.stdlib : getenv; fuseMulAdd = !getenv("DMD_KERN_NOMADD"); }
    code.n = 0;
    wideFp = false;
    import dmd.backend.kern.vec : vectorised;
    if (vectorised)     // (only the vectoriser makes v4 values)
        foreach (v; 0 .. ins.n) if (isVec(ins[v].ty) && (ins[v].fl & Flive)) { wideFp = true; break; }
    keepConstants();
    layout();
    callsLeft();
    useTbz = order.n < 1500;        // test-and-branch reaches 32 KB
    liveness();
    regalloc();
    // the constants that did not get a register are made where they are used
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if ((i.op == Op.kreg || i.op == Op.greg) && (i.fl & Flive) && regOf[v] == NOREG) i.op = i.op == Op.kreg ? Op.konst : Op.globaddr;
    }
    emit();
}

/// Write the code generated by a64Generate() as the code of sfunc, at the current offset of its segment
public void a64Write(Symbol* sfunc)
{
    const seg = sfunc.Sseg;
    const targ_size_t base = Offset(seg);
    uint p = 0;
    foreach (ref r; relocs[])
    {
        if (r.at > p) objmod.bytes(seg, base + p, code.p[p .. r.at]);
        // the relocation comes before the instruction: it may write to its place
        objmod.reftoident(seg, base + r.at, cast(Symbol*)r.sym, 0,
            r.kind == 0 ? CF.selfrel | CF.off | CF.selfrel26 : r.kind == 2 ? CF.add : 0);
        p = r.at;
    }
    if (code.n > p) objmod.bytes(seg, base + p, code.p[p .. code.n]);
    Offset(seg) = base + code.n;
    sfunc.Ssize = code.n;
    writeDebug(sfunc, base, 31);

    foreach (ref c; cfas[])
    {
        dwarf_CFA_set_loc(c.at);
        if (c.kind == 0) dwarf_CFA_set_reg_offset(c.reg, c.off);
        else dwarf_CFA_offset(c.reg, c.off);
    }
    writeEhTable(sfunc);
    sfunc.Sfunc.Fflags &= ~Fnothrow;
    if (!hasCalls) sfunc.Sfunc.Fflags |= Fnothrow;
}
