/**
 * AArch64 code generation of the 128 bit vector types of `core.simd` with NEON
 * (Advanced SIMD): their operators, constants, broadcasts, and the `__simd`,
 * `__simd_ib` and `__simd_sto` intrinsics, whose x86 `XMM` opcodes are done with
 * NEON instructions of the same effect.
 *
 * A vector is held in a V register as a whole (the backend's registers 32 .. 63),
 * loaded and stored with LDR/STR Qt like a 128 bit float.
 *
 * The encoders in `NEON` take the backend's register numbers, V registers as
 * either 0 .. 31 or 32 .. 63, and are meant to be shared by the code generators
 * that make NEON instructions.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/arm/neon.d, backend/arm/neon.d)
 */

module dmd.backend.arm.neon;

import core.stdc.stdio;
import core.stdc.stdlib;
import core.stdc.string;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.code;
import dmd.backend.x86.code_x86;
import dmd.backend.codebuilder;
import dmd.backend.el;
import dmd.backend.global : REGSIZE, mask, error;
import dmd.backend.oper;
import dmd.backend.ty;
import dmd.backend.type;
import dmd.backend.x86.xmm;
import dmd.backend.arm.cod1 : getlvalue, loadFromEA, storeToEA;
import dmd.backend.arm.cod1 : fixresult;
import dmd.backend.arm.cod3 : COND, movregconst;
import dmd.backend.arm.instr;

nothrow:
@safe:

/****************************** Encoders ******************************/

/// Encoders of the Advanced SIMD instructions, on 128 bits unless Q is 0
struct NEON
{
nothrow:
@safe:
static:
    private uint r(reg_t x) { return x & 31; }

    /// Three registers of the same type, https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimdsame
    uint same(uint U, uint size, uint opcode, reg_t Vm, reg_t Vn, reg_t Vd, uint Q = 1)
    {
        return (Q << 30) | (U << 29) | (0xE << 24) | (size << 22) | (1 << 21) | (r(Vm) << 16) |
               (opcode << 11) | (1 << 10) | (r(Vn) << 5) | r(Vd);
    }

    /// Two register miscellaneous, https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimdmisc
    uint misc(uint U, uint size, uint opcode, reg_t Vn, reg_t Vd, uint Q = 1)
    {
        return (Q << 30) | (U << 29) | (0xE << 24) | (size << 22) | (0x10 << 17) | (opcode << 12) |
               (2 << 10) | (r(Vn) << 5) | r(Vd);
    }

    /// Three registers of different types, https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimddiff
    uint diff(uint U, uint size, uint opcode, reg_t Vm, reg_t Vn, reg_t Vd, uint Q = 0)
    {
        return (Q << 30) | (U << 29) | (0xE << 24) | (size << 22) | (1 << 21) | (r(Vm) << 16) |
               (opcode << 12) | (r(Vn) << 5) | r(Vd);
    }

    /// Shift by immediate, immhb the 7 bits immh:immb, https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimdshf
    uint shift(uint U, uint immhb, uint opcode, reg_t Vn, reg_t Vd, uint Q = 1)
    {
        assert(immhb >= 8 && immhb < 128);
        return (Q << 30) | (U << 29) | (0x1E << 23) | (immhb << 16) | (opcode << 11) | (1 << 10) |
               (r(Vn) << 5) | r(Vd);
    }

    /// Permute: UZP1 1, TRN1 2, ZIP1 3, UZP2 5, TRN2 6, ZIP2 7
    uint perm(uint size, uint opcode, reg_t Vm, reg_t Vn, reg_t Vd)
    {
        return (1 << 30) | (0xE << 24) | (size << 22) | (r(Vm) << 16) | (opcode << 12) | (2 << 10) |
               (r(Vn) << 5) | r(Vd);
    }

    /// EXT Vd.16B,Vn.16B,Vm.16B,#imm4: bytes imm4 .. 15 of Vn, then those of Vm
    uint ext(uint imm4, reg_t Vm, reg_t Vn, reg_t Vd)
    {
        assert(imm4 < 16);
        return (1 << 30) | (0x2E << 24) | (r(Vm) << 16) | (imm4 << 11) | (r(Vn) << 5) | r(Vd);
    }

    /// TBL Vd.16B,{Vn.16B},Vm.16B
    uint tbl(reg_t Vm, reg_t Vn, reg_t Vd)
    {
        return (1 << 30) | (0xE << 24) | (r(Vm) << 16) | (r(Vn) << 5) | r(Vd);
    }

    /// Copy, https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimdins
    uint copy(uint Q, uint op, uint imm5, uint imm4, reg_t Rn, reg_t Rd)
    {
        return (Q << 30) | (op << 29) | (0x70 << 21) | (imm5 << 16) | (imm4 << 11) | (1 << 10) |
               (r(Rn) << 5) | r(Rd);
    }

    /// imm5 of a lane of esize bytes at index
    uint imm5(uint esize, uint index)
    {
        switch (esize)
        {
            case 1: return (index << 1) | 1;
            case 2: return (index << 2) | 2;
            case 4: return (index << 3) | 4;
            case 8: return (index << 4) | 8;
            default: assert(0);
        }
    }

    /// DUP Vd.T,Vn.Ts[index]
    uint dupElem(uint esize, uint index, reg_t Vn, reg_t Vd) { return copy(1, 0, imm5(esize, index), 0, Vn, Vd); }

    /// DUP Vd.T,Wn or Xn
    uint dupGen(uint esize, reg_t Rn, reg_t Vd) { return copy(1, 0, imm5(esize, 0), 1, Rn, Vd); }

    /// INS Vd.Ts[di],Vn.Ts[si]
    uint insElem(uint esize, uint di, uint si, reg_t Vn, reg_t Vd)
    {
        return copy(1, 1, imm5(esize, di), si << log2(esize), Vn, Vd);
    }

    /// INS Vd.Ts[index],Wn or Xn
    uint insGen(uint esize, uint index, reg_t Rn, reg_t Vd) { return copy(1, 0, imm5(esize, index), 3, Rn, Vd); }

    /// UMOV Wd or Xd,Vn.Ts[index]
    uint umov(uint esize, uint index, reg_t Vn, reg_t Rd) { return copy(esize == 8, 0, imm5(esize, index), 7, Vn, Rd); }

    /// MOVI Vd.2D,#0
    uint zero(reg_t Vd) { return INSTR.movi_advsimd(1, 1, 0xE, 0, Vd); }

    /// MOVI Vd.2D,#-1
    uint ones(reg_t Vd) { return INSTR.movi_advsimd(1, 1, 0xE, 0xFF, Vd); }

    /// MOVI Vd.16B,#imm8
    uint movi16b(uint imm8, reg_t Vd) { return INSTR.movi_advsimd(1, 0, 0xE, imm8, Vd); }

    /// MOV Vd.16B,Vn.16B
    uint mov(reg_t Vn, reg_t Vd) { return INSTR.mov_orr_advsimd_reg(1, Vn & 31, Vd & 31); }

    uint log2(uint esize) { return esize == 1 ? 0 : esize == 2 ? 1 : esize == 4 ? 2 : 3; }

    // Bitwise, on the 16 bytes
    uint and(reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, 0, 3, Vm, Vn, Vd); }
    uint bic(reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, 1, 3, Vm, Vn, Vd); }    // Vn & ~Vm
    uint orr(reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, 2, 3, Vm, Vn, Vd); }
    uint eor(reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, 0, 3, Vm, Vn, Vd); }
    uint bsl(reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, 1, 3, Vm, Vn, Vd); }    // Vd ? Vn : Vm, bit by bit
    uint not(reg_t Vn, reg_t Vd) { return misc(1, 0, 5, Vn, Vd); }

    // Integer lanes of esize bytes
    uint add(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x10, Vm, Vn, Vd); }
    uint sub(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x10, Vm, Vn, Vd); }
    uint mul(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { assert(esize < 8); return same(0, log2(esize), 0x13, Vm, Vn, Vd); }
    uint neg(uint esize, reg_t Vn, reg_t Vd) { return misc(1, log2(esize), 0x0B, Vn, Vd); }
    uint abs(uint esize, reg_t Vn, reg_t Vd) { return misc(0, log2(esize), 0x0B, Vn, Vd); }
    uint cmeq(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x11, Vm, Vn, Vd); }
    uint cmgt(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x06, Vm, Vn, Vd); }
    uint cmge(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x07, Vm, Vn, Vd); }
    uint cmhi(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x06, Vm, Vn, Vd); }
    uint cmhs(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x07, Vm, Vn, Vd); }
    uint cmeqz(uint esize, reg_t Vn, reg_t Vd) { return misc(0, log2(esize), 0x09, Vn, Vd); }
    uint cmltz(uint esize, reg_t Vn, reg_t Vd) { return misc(0, log2(esize), 0x0A, Vn, Vd); }
    uint sshl(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x08, Vm, Vn, Vd); }
    uint ushl(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x08, Vm, Vn, Vd); }
    uint smax(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x0C, Vm, Vn, Vd); }
    uint smin(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x0D, Vm, Vn, Vd); }
    uint umax(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x0C, Vm, Vn, Vd); }
    uint umin(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x0D, Vm, Vn, Vd); }
    uint sqadd(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x01, Vm, Vn, Vd); }
    uint uqadd(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x01, Vm, Vn, Vd); }
    uint sqsub(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x05, Vm, Vn, Vd); }
    uint uqsub(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x05, Vm, Vn, Vd); }
    uint urhadd(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x02, Vm, Vn, Vd); }
    uint addp(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, log2(esize), 0x17, Vm, Vn, Vd); }
    uint sqrdmulh(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x16, Vm, Vn, Vd); }
    uint uabd(uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, log2(esize), 0x0E, Vm, Vn, Vd); }
    /// UADDLP Vd, Vn: the pairs of lanes of esize bytes added into lanes of twice that
    uint uaddlp(uint esize, reg_t Vn, reg_t Vd) { return misc(1, log2(esize), 0x02, Vn, Vd); }

    /// SMULL (Q 0) or SMULL2 (Q 1) Vd.2T,Vn.T,Vm.T, of lanes of esize bytes; UMULL with U 1
    uint mull(uint U, uint Q, uint esize, reg_t Vm, reg_t Vn, reg_t Vd) { return diff(U, log2(esize), 0xC, Vm, Vn, Vd, Q); }

    /// XTN, SQXTN, UQXTN, SQXTUN (Q 0), or XTN2.. (Q 1) to lanes of esize bytes
    uint xtn(uint Q, uint esize, reg_t Vn, reg_t Vd)    { return misc(0, log2(esize), 0x12, Vn, Vd, Q); }
    uint sqxtn(uint Q, uint esize, reg_t Vn, reg_t Vd)  { return misc(0, log2(esize), 0x14, Vn, Vd, Q); }
    uint sqxtun(uint Q, uint esize, reg_t Vn, reg_t Vd) { return misc(1, log2(esize), 0x12, Vn, Vd, Q); }

    /// SXTL (Q 0) or SXTL2 (Q 1) of lanes of esize bytes, UXTL with U 1
    uint xtl(uint U, uint Q, uint esize, reg_t Vn, reg_t Vd) { return shift(U, esize * 8, 0x14, Vn, Vd, Q); }

    /// SHL by imm, lanes of esize bytes
    uint shl(uint esize, uint imm, reg_t Vn, reg_t Vd) { assert(imm < esize * 8); return shift(0, esize * 8 + imm, 0x0A, Vn, Vd); }
    /// SSHR (U 0) or USHR (U 1) by imm in 1 .. esize * 8
    uint shr(uint U, uint esize, uint imm, reg_t Vn, reg_t Vd)
    {
        assert(imm >= 1 && imm <= esize * 8);
        return shift(U, esize * 16 - imm, 0x00, Vn, Vd);
    }

    // Floating point lanes, sz 0 for float, 1 for double
    uint fadd(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, sz, 0x1A, Vm, Vn, Vd); }
    uint fsub(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, 2 | sz, 0x1A, Vm, Vn, Vd); }
    uint fmul(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, sz, 0x1B, Vm, Vn, Vd); }
    uint fdiv(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, sz, 0x1F, Vm, Vn, Vd); }
    uint faddp(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, sz, 0x1A, Vm, Vn, Vd); }
    uint fcmeq(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, sz, 0x1C, Vm, Vn, Vd); }
    uint fcmge(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, sz, 0x1C, Vm, Vn, Vd); }
    uint fcmgt(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(1, 2 | sz, 0x1C, Vm, Vn, Vd); }
    uint frecps(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, sz, 0x1F, Vm, Vn, Vd); }
    uint frsqrts(uint sz, reg_t Vm, reg_t Vn, reg_t Vd) { return same(0, 2 | sz, 0x1F, Vm, Vn, Vd); }
    uint fneg(uint sz, reg_t Vn, reg_t Vd) { return misc(1, 2 | sz, 0x0F, Vn, Vd); }
    uint fabs(uint sz, reg_t Vn, reg_t Vd) { return misc(0, 2 | sz, 0x0F, Vn, Vd); }
    uint fsqrt(uint sz, reg_t Vn, reg_t Vd) { return misc(1, 2 | sz, 0x1F, Vn, Vd); }
    uint frecpe(uint sz, reg_t Vn, reg_t Vd) { return misc(0, 2 | sz, 0x1D, Vn, Vd); }
    uint frsqrte(uint sz, reg_t Vn, reg_t Vd) { return misc(1, 2 | sz, 0x1D, Vn, Vd); }
    uint scvtf(uint sz, reg_t Vn, reg_t Vd) { return misc(0, sz, 0x1D, Vn, Vd); }
    uint ucvtf(uint sz, reg_t Vn, reg_t Vd) { return misc(1, sz, 0x1D, Vn, Vd); }
    uint fcvtzs(uint sz, reg_t Vn, reg_t Vd) { return misc(0, 2 | sz, 0x1B, Vn, Vd); }
    uint fcvtns(uint sz, reg_t Vn, reg_t Vd) { return misc(0, sz, 0x1A, Vn, Vd); }
    /// FRINTN (mode 0), FRINTM (1), FRINTP (2), FRINTZ (3), FRINTI (4, the current mode)
    uint frint(uint mode, uint sz, reg_t Vn, reg_t Vd)
    {
        switch (mode)
        {
            case 0: return misc(0, sz, 0x18, Vn, Vd);
            case 1: return misc(0, sz, 0x19, Vn, Vd);
            case 2: return misc(0, 2 | sz, 0x18, Vn, Vd);
            case 3: return misc(0, 2 | sz, 0x19, Vn, Vd);
            case 4: return misc(1, 2 | sz, 0x19, Vn, Vd);
            default: assert(0);
        }
    }
    /// FCVTL Vd.2D,Vn.2S
    uint fcvtl(reg_t Vn, reg_t Vd) { return misc(0, 1, 0x17, Vn, Vd, 0); }
    /// FCVTN Vd.2S,Vn.2D, the upper half of Vd zero
    uint fcvtn(reg_t Vn, reg_t Vd) { return misc(0, 1, 0x16, Vn, Vd, 0); }

    /// FCVT Sd,Dn (to 0) or Dd,Sn (to 1)
    uint fcvtScalar(uint toDouble, reg_t Vn, reg_t Vd)
    {
        return toDouble ? INSTR.fcvt_float(0, 5, Vn, Vd)      // FCVT Dd,Sn
                        : INSTR.fcvt_float(1, 4, Vn, Vd);     // FCVT Sd,Dn
    }
}

/****************************** Types ******************************/

/// The size in bytes of the lanes of the vector type
uint laneSize(tym_t tym)
{
    switch (tybasic(tym))
    {
        case TYschar16, TYuchar16:  return 1;
        case TYshort8, TYushort8:   return 2;
        case TYlong4, TYulong4, TYfloat4:   return 4;
        case TYllong2, TYullong2, TYdouble2: return 8;
        default:
            assert(0);
    }
}

/// Whether it is a vector of floats or doubles
bool isFloatVec(tym_t tym) { return tybasic(tym) == TYfloat4 || tybasic(tym) == TYdouble2; }

/// 0 for a vector of floats, 1 of doubles
uint fsz(tym_t tym) { return tybasic(tym) == TYdouble2; }

/**************************
 * Whether the elem is generated by `cdneon()`.
 */
@trusted
bool isNeonElem(const elem* e)
{
    switch (e.Eoper)
    {
        case OPvector, OPvecsto, OPvecfill:
            return true;
        case OPconst:
        case OPadd, OPmin, OPmul, OPdiv, OPand, OPor, OPxor:
        case OPshl, OPshr, OPashr:
        case OPneg, OPcom:
        case OPeqeq, OPne, OPlt, OPle, OPgt, OPge:
        case OPaddass, OPminass, OPmulass, OPdivass, OPandass, OPorass, OPxorass:
        case OPshlass, OPshrass, OPashrass:
            return tyvector(e.Ety) && tysize(e.Ety) == 16;
        default:
            return false;
    }
}

/****************************** Code generation ******************************/

private:

/// Registers for a vector result, from those wanted
regm_t vecRegs(regm_t pretregs, regm_t avoid = 0)
{
    regm_t r = pretregs & INSTR.FLOATREGS & ~avoid;
    return r ? r : INSTR.FLOATREGS & ~avoid;
}

/// A scratch V register, not in keep
reg_t scratchV(ref CodeBuilder cdb, regm_t keep)
{
    regm_t m = INSTR.FLOATREGS & ~keep;
    return allocreg(cdb, m, TYfloat4);
}

/// A scratch general register, not in keep
reg_t scratchX(ref CodeBuilder cdb, regm_t keep)
{
    regm_t m = INSTR.ALLREGS & ~keep;
    return allocreg(cdb, m, TYllong);
}

/***********************
 * Load the 16 byte constant lo, hi into Vd.
 */
@trusted
void loadVecConst(ref CGstate cg, ref CodeBuilder cdb, reg_t Vd, ulong lo, ulong hi, regm_t keep)
{
    if (lo == hi)
    {
        if (lo == 0)
            return cdb.gen1(NEON.zero(Vd));                     // MOVI Vd.2D,#0
        // MOVI Vd.2D,#imm when each byte is 0 or FF
        uint abcdefgh = 0;
        bool bytemask = true;
        foreach (i; 0 .. 8)
        {
            const b = (lo >> (i * 8)) & 0xFF;
            if (b == 0xFF)
                abcdefgh |= 1 << i;
            else if (b != 0)
                bytemask = false;
        }
        if (bytemask)
            return cdb.gen1(INSTR.movi_advsimd(1, 1, 0xE, abcdefgh, Vd));
        // MOVI Vd.16B,#imm8 when the bytes are the same
        if (lo == (lo & 0xFF) * 0x0101_0101_0101_0101)
            return cdb.gen1(NEON.movi16b(cast(uint)(lo & 0xFF), Vd));
        const reg_t X = scratchX(cdb, keep | mask(Vd));
        if ((lo >> 32) == (lo & 0xFFFF_FFFF))
        {
            movregconst(cdb, X, lo & 0xFFFF_FFFF, 0);
            cdb.gen1(NEON.dupGen(4, X, Vd));                    // DUP Vd.4S,Wn
        }
        else
        {
            movregconst(cdb, X, lo, 64);
            cdb.gen1(NEON.dupGen(8, X, Vd));                    // DUP Vd.2D,Xn
        }
        return;
    }
    const reg_t X = scratchX(cdb, keep | mask(Vd));
    movregconst(cdb, X, lo, 64);
    cdb.gen1(INSTR.fmov_float_gen(1, 1, 0, 7, X, Vd));          // FMOV Dd,Xn
    if (hi != 0)
    {
        movregconst(cdb, X, hi, 64);
        cdb.gen1(NEON.insGen(8, 1, X, Vd));                     // INS Vd.D[1],Xn
    }
}

/***********************
 * Evaluate the vector e into a V register, which is only read.
 */
@trusted
reg_t evalRead(ref CGstate cg, ref CodeBuilder cdb, elem* e, regm_t keep, bool constflag = true)
{
    regm_t retregs = INSTR.FLOATREGS & ~keep;
    scodelem(cg, cdb, e, retregs, keep, constflag);
    return findreg(retregs);
}

/***********************
 * Evaluate the operands of a binary operator, both only read.
 */
@trusted
void evalOperands(ref CGstate cg, ref CodeBuilder cdb, elem* e1, elem* e2, out reg_t Vn, out reg_t Vm)
{
    regm_t retregs1 = INSTR.FLOATREGS;
    codelem(cg, cdb, e1, retregs1, !el_sideeffect(e2));
    Vn = findreg(retregs1);
    if (e2 == e1)
    {
        Vm = Vn;
        return;
    }
    regm_t retregs2 = INSTR.FLOATREGS & ~retregs1;
    if (e2.Eoper == OPvar && e2.Vsym.Sfl == FL.reg && (e2.Vsym.Sregm & INSTR.FLOATREGS) == e2.Vsym.Sregm &&
        tysize(e2.Vsym.Stype.Tty) == 16)
        retregs2 |= e2.Vsym.Sregm;
    scodelem(cg, cdb, e2, retregs2, retregs1, true);
    Vm = findreg(retregs2);
}

/// Whether e is the vector constant of all ones
@trusted
bool isAllOnes(const elem* e)
{
    return e.Eoper == OPconst && e.EV.Vullong2[0] == ~0UL && e.EV.Vullong2[1] == ~0UL;
}

/***********************
 * Emit Vd = Vn op Vm for the vector operator op on vectors of type tym.
 * Vd may be the same as Vn or Vm.
 */
@trusted
void emitBinary(ref CodeBuilder cdb, OPER op, tym_t tym, reg_t Vd, reg_t Vn, reg_t Vm, regm_t keep)
{
    const es = laneSize(tym);
    const fl = isFloatVec(tym);
    const sz = fsz(tym);
    const uns = tyuns(tym) != 0;
    switch (op)
    {
        case OPadd: cdb.gen1(fl ? NEON.fadd(sz, Vm, Vn, Vd) : NEON.add(es, Vm, Vn, Vd)); break;
        case OPmin: cdb.gen1(fl ? NEON.fsub(sz, Vm, Vn, Vd) : NEON.sub(es, Vm, Vn, Vd)); break;
        case OPmul: cdb.gen1(fl ? NEON.fmul(sz, Vm, Vn, Vd) : NEON.mul(es, Vm, Vn, Vd)); break;
        case OPdiv: assert(fl); cdb.gen1(NEON.fdiv(sz, Vm, Vn, Vd)); break;
        case OPand: cdb.gen1(NEON.and(Vm, Vn, Vd)); break;
        case OPor:  cdb.gen1(NEON.orr(Vm, Vn, Vd)); break;
        case OPxor: cdb.gen1(NEON.eor(Vm, Vn, Vd)); break;

        case OPshl:
            cdb.gen1(uns ? NEON.ushl(es, Vm, Vn, Vd) : NEON.sshl(es, Vm, Vn, Vd));
            break;
        case OPshr:
        case OPashr:
        {
            // shift left by the negated counts
            const reg_t Vt = scratchV(cdb, keep | mask(Vn) | mask(Vm) | mask(Vd));
            cdb.gen1(NEON.neg(es, Vm, Vt));
            cdb.gen1(op == OPshr ? NEON.ushl(es, Vt, Vn, Vd) : NEON.sshl(es, Vt, Vn, Vd));
            break;
        }

        // all ones in the lanes where the comparison holds
        case OPeqeq: cdb.gen1(fl ? NEON.fcmeq(sz, Vm, Vn, Vd) : NEON.cmeq(es, Vm, Vn, Vd)); break;
        case OPgt:   cdb.gen1(fl ? NEON.fcmgt(sz, Vm, Vn, Vd) : uns ? NEON.cmhi(es, Vm, Vn, Vd) : NEON.cmgt(es, Vm, Vn, Vd)); break;
        case OPge:   cdb.gen1(fl ? NEON.fcmge(sz, Vm, Vn, Vd) : uns ? NEON.cmhs(es, Vm, Vn, Vd) : NEON.cmge(es, Vm, Vn, Vd)); break;
        case OPlt:   cdb.gen1(fl ? NEON.fcmgt(sz, Vn, Vm, Vd) : uns ? NEON.cmhi(es, Vn, Vm, Vd) : NEON.cmgt(es, Vn, Vm, Vd)); break;
        case OPle:   cdb.gen1(fl ? NEON.fcmge(sz, Vn, Vm, Vd) : uns ? NEON.cmhs(es, Vn, Vm, Vd) : NEON.cmge(es, Vn, Vm, Vd)); break;
        case OPne:
            cdb.gen1(fl ? NEON.fcmeq(sz, Vm, Vn, Vd) : NEON.cmeq(es, Vm, Vn, Vd));
            cdb.gen1(NEON.not(Vd, Vd));
            break;

        default:
            assert(0);
    }
}

/***********************
 * The vector type whose lanes the operator e works on: that of its left
 * operand, as on x86 (see xmmoperator). e.Ety can differ: when the optimizer
 * replaces a variable by the expression assigned to it, the expression takes
 * the variable's type, so `cast(void16)(a * b)` of float4 a and b becomes a
 * multiply typed void16 (byte lanes).
 */
@trusted
tym_t operandType(const elem* e)
{
    const t1 = tybasic(e.E1.Ety);
    return tyvector(t1) && tysize(t1) == 16 ? t1 : tybasic(e.Ety);
}

/// The operator of an assignment operator
OPER opOfAss(OPER op)
{
    switch (op)
    {
        case OPaddass:  return OPadd;
        case OPminass:  return OPmin;
        case OPmulass:  return OPmul;
        case OPdivass:  return OPdiv;
        case OPandass:  return OPand;
        case OPorass:   return OPor;
        case OPxorass:  return OPxor;
        case OPshlass:  return OPshl;
        case OPshrass:  return OPshr;
        case OPashrass: return OPashr;
        default:        assert(0);
    }
}

public:

/***********************
 * Generate code for a vector operation, for which `isNeonElem(e)`.
 */
@trusted
void cdneon(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)
{
    //printf("cdneon(e = %p, pretregs = %s)\n", e, regm_str(pretregs)); elem_print(e);
    const tym = tybasic(e.Ety);
    switch (e.Eoper)
    {
        case OPvector:
            return cdneonSimd(cg, cdb, e, pretregs);
        case OPvecsto:
            return cdneonSimdSto(cg, cdb, e, pretregs);
        default:
            break;
    }

    if (pretregs == 0 && !OTassign(e.Eoper))
    {
        // evaluate only for the side effects
        if (OTbinary(e.Eoper))
        {
            codelem(cg, cdb, e.E1, pretregs, false);
            regm_t r = 0;
            codelem(cg, cdb, e.E2, r, false);
        }
        else if (OTunary(e.Eoper))
            codelem(cg, cdb, e.E1, pretregs, false);
        freenode(e);
        return;
    }

    switch (e.Eoper)
    {
        case OPconst:
        {
            regm_t retregs = vecRegs(pretregs);
            const reg_t Vd = allocreg(cdb, retregs, tym);
            loadVecConst(cg, cdb, Vd, e.EV.Vullong2[0], e.EV.Vullong2[1], 0);
            return fixresult(cg, cdb, e, retregs, pretregs);
        }

        case OPvecfill:
        {
            elem* e1 = e.E1;
            /* The lanes are those of the element, not of e.Ety: the optimizer can
             * repaint a float4 broadcast as another vector type (such as void16).
             */
            const fe = tyfloating(e1.Ety) != 0;
            const es = fe ? tysize(e1.Ety) : laneSize(tym);
            if (e1.Eoper == OPconst)
            {
                // a constant broadcast is a vector constant
                ulong v;
                if (fe)
                {
                    if (es == 4)
                    {
                        float f = e1.EV.Vfloat;
                        v = *cast(uint*)&f;
                    }
                    else
                    {
                        double d = e1.EV.Vdouble;
                        v = *cast(ulong*)&d;
                    }
                }
                else
                    v = el_tolong(e1);
                ulong lo;
                foreach (i; 0 .. 8 / es)
                    lo |= (v & (es == 8 ? ~0UL : (1UL << (es * 8)) - 1)) << (i * es * 8);
                freenode(e1);
                regm_t retregs = vecRegs(pretregs);
                const reg_t Vd = allocreg(cdb, retregs, tym);
                loadVecConst(cg, cdb, Vd, lo, lo, 0);
                return fixresult(cg, cdb, e, retregs, pretregs);
            }
            if (tyfloating(e1.Ety))
            {
                regm_t retregs1 = INSTR.FLOATREGS;
                codelem(cg, cdb, e1, retregs1, true);
                const reg_t Vn = findreg(retregs1);
                regm_t retregs = vecRegs(pretregs);
                const reg_t Vd = allocreg(cdb, retregs, tym);
                cdb.gen1(NEON.dupElem(es, 0, Vn, Vd));          // DUP Vd.T,Vn.T[0]
                return fixresult(cg, cdb, e, retregs, pretregs);
            }
            regm_t retregs1 = cg.allregs;
            codelem(cg, cdb, e1, retregs1, true);
            const reg_t Rn = findreg(retregs1);
            regm_t retregs = vecRegs(pretregs);
            const reg_t Vd = allocreg(cdb, retregs, tym);
            cdb.gen1(NEON.dupGen(es, Rn, Vd));                  // DUP Vd.T,Wn or Xn
            return fixresult(cg, cdb, e, retregs, pretregs);
        }

        case OPneg:
        case OPcom:
        {
            const tymo = operandType(e);
            regm_t retregs1 = INSTR.FLOATREGS;
            codelem(cg, cdb, e.E1, retregs1, true);
            const reg_t Vn = findreg(retregs1);
            regm_t retregs = vecRegs(pretregs);
            const reg_t Vd = allocreg(cdb, retregs, tym);
            if (e.Eoper == OPcom)
                cdb.gen1(NEON.not(Vn, Vd));
            else if (isFloatVec(tymo))
                cdb.gen1(NEON.fneg(fsz(tymo), Vn, Vd));
            else
                cdb.gen1(NEON.neg(laneSize(tymo), Vn, Vd));
            return fixresult(cg, cdb, e, retregs, pretregs);
        }

        case OPaddass, OPminass, OPmulass, OPdivass, OPandass, OPorass, OPxorass:
        case OPshlass, OPshrass, OPashrass:
            return neonOpAss(cg, cdb, e, pretregs);

        default:
            break;
    }

    // binary operators
    elem* e1 = e.E1;
    elem* e2 = e.E2;
    const OPER op = e.Eoper;

    // x ^ ~0 is NOT x
    if (op == OPxor && (isAllOnes(e2) || isAllOnes(e1)))
    {
        elem* ex = isAllOnes(e2) ? e1 : e2;
        regm_t retregs1 = INSTR.FLOATREGS;
        codelem(cg, cdb, ex, retregs1, true);
        const reg_t Vn = findreg(retregs1);
        freenode(isAllOnes(e2) ? e2 : e1);
        regm_t retregs = vecRegs(pretregs);
        const reg_t Vd = allocreg(cdb, retregs, tym);
        cdb.gen1(NEON.not(Vn, Vd));
        return fixresult(cg, cdb, e, retregs, pretregs);
    }

    // the lanes are those of the operands (comparisons have a mask type)
    const tymo = operandType(e);

    reg_t Vn, Vm;
    evalOperands(cg, cdb, e1, e2, Vn, Vm);
    regm_t retregs = vecRegs(pretregs);
    const reg_t Vd = allocreg(cdb, retregs, tym);
    emitBinary(cdb, op, tymo, Vd, Vn, Vm, mask(Vn) | mask(Vm));
    fixresult(cg, cdb, e, retregs, pretregs);
}

/***********************
 * The assignment operators: e1 op= e2.
 */
@trusted
private void neonOpAss(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)
{
    elem* e1 = e.E1;
    elem* e2 = e.E2;
    const tym = tybasic(e1.Ety);

    // the right operand first, as getlvalue() leaves its address registers
    regm_t retregs2 = INSTR.FLOATREGS;
    codelem(cg, cdb, e2, retregs2, false);
    const reg_t Vm = findreg(retregs2);

    code cs;
    getlvalue(cg, cdb, cs, e1, retregs2, RM.rw);
    reg_t Vd;
    regm_t retregs;
    if (cs.reg != NOREG)
    {
        // a register variable
        Vd = cs.reg;
        retregs = mask(Vd);
        getregs(cdb, retregs);
        emitBinary(cdb, opOfAss(e.Eoper), tym, Vd, Vd, Vm, retregs2);
    }
    else
    {
        const regm_t keep = retregs2 | mask(cs.base) | mask(cs.index);
        retregs = vecRegs(pretregs, keep);
        Vd = allocreg(cdb, retregs, tym);
        code csl = cs;
        loadFromEA(csl, Vd, 16, 16);
        cdb.gen(&csl);
        emitBinary(cdb, opOfAss(e.Eoper), tym, Vd, Vd, Vm, keep);
        storeToEA(cs, Vd, 16);
        cdb.gen(&cs);
    }
    freenode(e1);
    fixresult(cg, cdb, e, retregs, pretregs);
}

/****************************** __simd ******************************/

/// Report an XMM opcode with no NEON equivalent
@trusted
private void unsupported(elem* e, uint op)
{
    if (cgstate.pass == BackendPass.final_)
        error(e.Esrcpos, "`__simd` opcode 0x%x is not supported for AArch64", op);
}

/***********************
 * Generate code for OPvector, `__simd()` and `__simd_ib()`, whose tree is
 *    vector
 *      |
 *    param
 *    /   \
 *  param op2 (or imm8)
 *  /   \
 * op   op1
 * or with a 4th parameter imm8. As for the x86 instruction `op xmm,xmm/mem`, the
 * first operand is the destination and the second the source, or with only
 * one operand it is the source.
 */
@trusted
void cdneonSimd(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)
{
    const n = el_nparams(e.E1);
    elem*[4] params;
    if (n < 2 || n > 4)
    {
        // nothing the intrinsics make
        regm_t r = 0;
        codelem(cg, cdb, e.E1, r, false);
        return;
    }
    elem** tmp = params.ptr;
    el_paramArray(&tmp, e.E1);

    if (pretregs == 0)
    {
        // evaluate for the side effects only
        foreach (i; 0 .. n)
        {
            regm_t r = 0;
            codelem(cg, cdb, params[i], r, false);
        }
        freenode(e);
        return;
    }

    elem* eop = params[0];
    const uint op = cast(uint)el_tolong(eop);
    freenode(eop);

    elem* dst = n >= 3 ? params[1] : null;              // the destination, also an operand
    elem* src = n >= 3 ? params[2] : params[1];         // the source
    uint imm = 0;
    bool hasImm = false;
    if (n == 4)
    {
        elem* eimm = params[3];
        if (eimm.Eoper != OPconst)
            error(eimm.Esrcpos, "last parameter to `__simd()` must be a constant");
        else
            imm = cast(uint)el_tolong(eimm) & 0xFF;
        freenode(eimm);
        hasImm = true;
    }
    else if (n == 3 && tybasic(src.Ety) == TYuchar && src.Eoper == OPconst)
    {
        // __simd_ib(op, v, imm8): the shifts by an immediate
        imm = cast(uint)el_tolong(src) & 0xFF;
        freenode(src);
        src = dst;
        dst = null;
        hasImm = true;
        return simdShiftImm(cg, cdb, e, op, src, imm, pretregs);
    }

    // Evaluate the operands: the destination's value then the source's
    reg_t Vdst = NOREG;
    regm_t keep = 0;
    if (dst)
    {
        regm_t r = INSTR.FLOATREGS;
        codelem(cg, cdb, dst, r, true);
        Vdst = findreg(r);
        keep |= r;
    }

    // the scalar sources: a general register, or a float in a V register
    reg_t Rsrc = NOREG;
    reg_t Vsrc = NOREG;
    const tysrc = tybasic(src.Ety);
    if (!tyvector(tysrc) && !tyfloating(tysrc))
    {
        regm_t r = cg.allregs & ~keep;
        scodelem(cg, cdb, src, r, keep, true);
        Rsrc = findreg(r);
        keep |= r;
    }
    else
    {
        regm_t r = INSTR.FLOATREGS & ~keep;
        if (src == dst)
            r = mask(Vdst);
        else
            scodelem(cg, cdb, src, r, keep, true);
        Vsrc = findreg(r);
        keep |= r;
    }
    const uint srcSize = tysize(tysrc);

    regm_t retregs = vecRegs(pretregs, keep);
    const reg_t Vd = allocreg(cdb, retregs, e.Ety);
    keep |= retregs;

    // Vd = Vdst, the value the instructions merge into
    void fromDst()
    {
        if (Vdst == NOREG)
            cdb.gen1(NEON.zero(Vd));
        else
            cdb.gen1(NEON.mov(Vdst, Vd));
    }
    reg_t tmpV() { const r = scratchV(cdb, keep); keep |= mask(r); return r; }
    reg_t tmpX() { const r = scratchX(cdb, keep); keep |= mask(r); return r; }
    reg_t dstOr0() { if (Vdst != NOREG) return Vdst; const t = tmpV(); cdb.gen1(NEON.zero(t)); return t; }
    void gen(uint ins) { cdb.gen1(ins); }

    // The packed operation then lane 0 of it into a copy of the destination
    void scalar(uint es, void delegate(reg_t Vt) nothrow packed)
    {
        const reg_t Vt = tmpV();
        packed(Vt);
        fromDst();
        gen(NEON.insElem(es, 0, 0, Vt, Vd));
    }

    // Vd = Vdst op Vsrc
    reg_t A() { return dstOr0(); }
    alias B = Vsrc;

    // max and min as x86 has them: the source when either is a NaN or both are zero
    void fmaxmin(uint sz, bool max, reg_t D)
    {
        const reg_t a = A();
        const reg_t Vt = tmpV();
        gen(max ? NEON.fcmgt(sz, B, a, Vt) : NEON.fcmgt(sz, a, B, Vt));     // where a is the one
        gen(NEON.mov(Vt, D));
        gen(NEON.bsl(B, a, D));                         // D ? a : B
    }

    // a comparison of floats, x86 predicate imm
    bool fcmp(uint sz, uint pred, reg_t D)
    {
        const reg_t a = A();
        switch (pred & 0x1F)
        {
            case 0x00, 0x10:    gen(NEON.fcmeq(sz, B, a, D)); break;    // EQ
            case 0x01, 0x11:    gen(NEON.fcmgt(sz, a, B, D)); break;    // LT
            case 0x02, 0x12:    gen(NEON.fcmge(sz, a, B, D)); break;    // LE
            case 0x05, 0x15:    gen(NEON.fcmgt(sz, a, B, D)); gen(NEON.not(D, D)); break;  // NLT
            case 0x06, 0x16:    gen(NEON.fcmge(sz, a, B, D)); gen(NEON.not(D, D)); break;  // NLE
            case 0x04, 0x14:    gen(NEON.fcmeq(sz, B, a, D)); gen(NEON.not(D, D)); break;  // NEQ
            case 0x09, 0x19:    gen(NEON.fcmge(sz, B, a, D)); gen(NEON.not(D, D)); break;  // NGE
            case 0x0A, 0x1A:    gen(NEON.fcmgt(sz, B, a, D)); gen(NEON.not(D, D)); break;  // NGT
            case 0x0D, 0x1D:    gen(NEON.fcmge(sz, B, a, D)); break;    // GE
            case 0x0E, 0x1E:    gen(NEON.fcmgt(sz, B, a, D)); break;    // GT
            case 0x0B, 0x1B:    gen(NEON.zero(D)); break;               // FALSE
            case 0x0F, 0x1F:    gen(NEON.ones(D)); break;               // TRUE
            case 0x03, 0x13, 0x07, 0x17:                                // UNORD, ORD
            {
                const reg_t Vt = tmpV();
                gen(NEON.fcmeq(sz, a, a, D));
                gen(NEON.fcmeq(sz, B, B, Vt));
                gen(NEON.and(Vt, D, D));
                if ((pred & 7) == 3)
                    gen(NEON.not(D, D));
                break;
            }
            case 0x08, 0x18, 0x0C, 0x1C:                                // EQ_UQ, NEQ_OQ
            {
                const reg_t Vt = tmpV();
                gen(NEON.fcmgt(sz, B, a, D));
                gen(NEON.fcmgt(sz, a, B, Vt));
                gen(NEON.orr(Vt, D, D));
                if ((pred & 0xF) == 8)
                    gen(NEON.not(D, D));
                break;
            }
            default:
                assert(0);
        }
        return true;
    }

    // a shift of the lanes of a by the count in the low 64 bits of the source
    void shiftByCount(uint es, uint kind)  // kind 0 left, 1 logical right, 2 arithmetic right
    {
        const reg_t a = A();
        const reg_t X = tmpX();
        gen(NEON.umov(8, 0, B, X));                                     // UMOV Xt,Vsrc.D[0]
        gen(INSTR.cmp_imm(1, 0, es * 8, cast(ubyte)X));                // CMP Xt,#bits
        const reg_t Xb = tmpX();
        movregconst(cdb, Xb, es * 8, 64);
        gen(INSTR.csel(1, cast(ubyte)X, COND.cs, cast(ubyte)Xb, cast(ubyte)X)); // CSEL Xt,Xb,Xt,HS
        if (kind)
            gen(INSTR.neg_sub_addsub_shift(1, 0, 0, X, 0, X));          // NEG Xt,Xt
        const reg_t Vt = tmpV();
        gen(NEON.dupGen(es, X, Vt));
        gen(kind == 2 ? NEON.sshl(es, Vt, a, Vd) : NEON.ushl(es, Vt, a, Vd));
    }

    // a shuffle of lanes of es bytes: Vd lane i is lane sel[i] of Vdst (sel < lanes) or of Vsrc
    void shuffle(uint es, const(ubyte)[] sel)
    {
        const lanes = 16 / es;
        const reg_t a = A();
        foreach (i, s; sel)
        {
            if (s < lanes)
                gen(NEON.insElem(es, cast(uint)i, s, a, Vd));
            else
                gen(NEON.insElem(es, cast(uint)i, s - lanes, B, Vd));
        }
    }

    bool ok = true;
    switch (op)
    {
        // Packed arithmetic
        case ADDPS: gen(NEON.fadd(0, B, A(), Vd)); break;
        case ADDPD: gen(NEON.fadd(1, B, A(), Vd)); break;
        case SUBPS: gen(NEON.fsub(0, B, A(), Vd)); break;
        case SUBPD: gen(NEON.fsub(1, B, A(), Vd)); break;
        case MULPS: gen(NEON.fmul(0, B, A(), Vd)); break;
        case MULPD: gen(NEON.fmul(1, B, A(), Vd)); break;
        case DIVPS: gen(NEON.fdiv(0, B, A(), Vd)); break;
        case DIVPD: gen(NEON.fdiv(1, B, A(), Vd)); break;
        case PADDB: gen(NEON.add(1, B, A(), Vd)); break;
        case PADDW: gen(NEON.add(2, B, A(), Vd)); break;
        case PADDD: gen(NEON.add(4, B, A(), Vd)); break;
        case PADDQ: gen(NEON.add(8, B, A(), Vd)); break;
        case PSUBB: gen(NEON.sub(1, B, A(), Vd)); break;
        case PSUBW: gen(NEON.sub(2, B, A(), Vd)); break;
        case PSUBD: gen(NEON.sub(4, B, A(), Vd)); break;
        case PSUBQ: gen(NEON.sub(8, B, A(), Vd)); break;
        case PMULLW: gen(NEON.mul(2, B, A(), Vd)); break;
        case PMULLD: gen(NEON.mul(4, B, A(), Vd)); break;
        case PADDSB:  gen(NEON.sqadd(1, B, A(), Vd)); break;
        case PADDSW:  gen(NEON.sqadd(2, B, A(), Vd)); break;
        case PADDUSB: gen(NEON.uqadd(1, B, A(), Vd)); break;
        case PADDUSW: gen(NEON.uqadd(2, B, A(), Vd)); break;
        case PSUBSB:  gen(NEON.sqsub(1, B, A(), Vd)); break;
        case PSUBSW:  gen(NEON.sqsub(2, B, A(), Vd)); break;
        case PSUBUSB: gen(NEON.uqsub(1, B, A(), Vd)); break;
        case PSUBUSW: gen(NEON.uqsub(2, B, A(), Vd)); break;
        case PAVGB:   gen(NEON.urhadd(1, B, A(), Vd)); break;
        case PAVGW:   gen(NEON.urhadd(2, B, A(), Vd)); break;
        case PMAXSB:  gen(NEON.smax(1, B, A(), Vd)); break;
        case PMAXSW:  gen(NEON.smax(2, B, A(), Vd)); break;
        case PMAXSD:  gen(NEON.smax(4, B, A(), Vd)); break;
        case PMAXUB:  gen(NEON.umax(1, B, A(), Vd)); break;
        case PMAXUW:  gen(NEON.umax(2, B, A(), Vd)); break;
        case PMAXUD:  gen(NEON.umax(4, B, A(), Vd)); break;
        case PMINSB:  gen(NEON.smin(1, B, A(), Vd)); break;
        case PMINSW:  gen(NEON.smin(2, B, A(), Vd)); break;
        case PMINSD:  gen(NEON.smin(4, B, A(), Vd)); break;
        case PMINUB:  gen(NEON.umin(1, B, A(), Vd)); break;
        case PMINUW:  gen(NEON.umin(2, B, A(), Vd)); break;
        case PMINUD:  gen(NEON.umin(4, B, A(), Vd)); break;
        case PABSB:   gen(NEON.abs(1, B, Vd)); break;
        case PABSW:   gen(NEON.abs(2, B, Vd)); break;
        case PABSD:   gen(NEON.abs(4, B, Vd)); break;
        case MAXPS:   fmaxmin(0, true, Vd); break;
        case MAXPD:   fmaxmin(1, true, Vd); break;
        case MINPS:   fmaxmin(0, false, Vd); break;
        case MINPD:   fmaxmin(1, false, Vd); break;
        case SQRTPS:  gen(NEON.fsqrt(0, B, Vd)); break;
        case SQRTPD:  gen(NEON.fsqrt(1, B, Vd)); break;
        case RCPPS:
        {
            // the estimate and a Newton-Raphson step, more precise than x86's
            const reg_t Vt = tmpV();
            gen(NEON.frecpe(0, B, Vd));
            gen(NEON.frecps(0, Vd, B, Vt));
            gen(NEON.fmul(0, Vt, Vd, Vd));
            break;
        }
        case RSQRTPS:
        {
            const reg_t Vt = tmpV();
            gen(NEON.frsqrte(0, B, Vd));
            gen(NEON.fmul(0, Vd, B, Vt));
            gen(NEON.frsqrts(0, Vd, Vt, Vt));
            gen(NEON.fmul(0, Vt, Vd, Vd));
            break;
        }

        // Scalar arithmetic on lane 0, the other lanes those of the destination
        case ADDSS: scalar(4, (t) { gen(NEON.fadd(0, B, A(), t)); }); break;
        case ADDSD: scalar(8, (t) { gen(NEON.fadd(1, B, A(), t)); }); break;
        case SUBSS: scalar(4, (t) { gen(NEON.fsub(0, B, A(), t)); }); break;
        case SUBSD: scalar(8, (t) { gen(NEON.fsub(1, B, A(), t)); }); break;
        case MULSS: scalar(4, (t) { gen(NEON.fmul(0, B, A(), t)); }); break;
        case MULSD: scalar(8, (t) { gen(NEON.fmul(1, B, A(), t)); }); break;
        case DIVSS: scalar(4, (t) { gen(NEON.fdiv(0, B, A(), t)); }); break;
        case DIVSD: scalar(8, (t) { gen(NEON.fdiv(1, B, A(), t)); }); break;
        case MAXSS: scalar(4, (t) { fmaxmin(0, true, t); }); break;
        case MAXSD: scalar(8, (t) { fmaxmin(1, true, t); }); break;
        case MINSS: scalar(4, (t) { fmaxmin(0, false, t); }); break;
        case MINSD: scalar(8, (t) { fmaxmin(1, false, t); }); break;
        case SQRTSS: scalar(4, (t) { gen(NEON.fsqrt(0, B, t)); }); break;
        case SQRTSD: scalar(8, (t) { gen(NEON.fsqrt(1, B, t)); }); break;
        case RCPSS:
            scalar(4, (t) {
                const reg_t Vt = tmpV();
                gen(NEON.frecpe(0, B, t));
                gen(NEON.frecps(0, t, B, Vt));
                gen(NEON.fmul(0, Vt, t, t));
            });
            break;
        case RSQRTSS:
            scalar(4, (t) {
                const reg_t Vt = tmpV();
                gen(NEON.frsqrte(0, B, t));
                gen(NEON.fmul(0, t, B, Vt));
                gen(NEON.frsqrts(0, t, Vt, Vt));
                gen(NEON.fmul(0, Vt, t, t));
            });
            break;

        // Bitwise
        case PAND, ANDPS, ANDPD:    gen(NEON.and(B, A(), Vd)); break;
        case POR, ORPS, ORPD:       gen(NEON.orr(B, A(), Vd)); break;
        case PXOR, XORPS, XORPD:    gen(NEON.eor(B, A(), Vd)); break;
        case PANDN, ANDNPS, ANDNPD: gen(NEON.bic(A(), B, Vd)); break;    // ~dst & src

        // Integer comparisons
        case PCMPEQB: gen(NEON.cmeq(1, B, A(), Vd)); break;
        case PCMPEQW: gen(NEON.cmeq(2, B, A(), Vd)); break;
        case PCMPEQD: gen(NEON.cmeq(4, B, A(), Vd)); break;
        case PCMPEQQ: gen(NEON.cmeq(8, B, A(), Vd)); break;
        case PCMPGTB: gen(NEON.cmgt(1, B, A(), Vd)); break;
        case PCMPGTW: gen(NEON.cmgt(2, B, A(), Vd)); break;
        case PCMPGTD: gen(NEON.cmgt(4, B, A(), Vd)); break;
        case PCMPGTQ: gen(NEON.cmgt(8, B, A(), Vd)); break;

        // Floating point comparisons
        case CMPPS: fcmp(0, imm, Vd); break;
        case CMPPD: fcmp(1, imm, Vd); break;
        case CMPSS: scalar(4, (t) { fcmp(0, imm, t); }); break;
        case CMPSD: scalar(8, (t) { fcmp(1, imm, t); }); break;

        // Shifts by the count in a vector
        case PSLLW: shiftByCount(2, 0); break;
        case PSLLD: shiftByCount(4, 0); break;
        case PSLLQ: shiftByCount(8, 0); break;
        case PSRLW: shiftByCount(2, 1); break;
        case PSRLD: shiftByCount(4, 1); break;
        case PSRLQ: shiftByCount(8, 1); break;
        case PSRAW: shiftByCount(2, 2); break;
        case PSRAD: shiftByCount(4, 2); break;

        // Interleaving
        case PUNPCKLBW:            gen(NEON.perm(0, 3, B, A(), Vd)); break;    // ZIP1 .16B
        case PUNPCKHBW:            gen(NEON.perm(0, 7, B, A(), Vd)); break;    // ZIP2 .16B
        case PUNPCKLWD:            gen(NEON.perm(1, 3, B, A(), Vd)); break;
        case PUNPCKHWD:            gen(NEON.perm(1, 7, B, A(), Vd)); break;
        case PUNPCKLDQ, UNPCKLPS:  gen(NEON.perm(2, 3, B, A(), Vd)); break;
        case PUNPCKHDQ, UNPCKHPS:  gen(NEON.perm(2, 7, B, A(), Vd)); break;
        case PUNPCKLQDQ, UNPCKLPD: gen(NEON.perm(3, 3, B, A(), Vd)); break;
        case PUNPCKHQDQ, UNPCKHPD: gen(NEON.perm(3, 7, B, A(), Vd)); break;
        case MOVLHPS:   // also LODHPS
            if (Rsrc != NOREG)
            {
                fromDst();
                gen(NEON.insGen(8, 1, Rsrc, Vd));
            }
            else
                gen(NEON.perm(3, 3, B, A(), Vd));                               // ZIP1 .2D: dst.lo, src.lo
            break;
        case MOVHLPS:
            if (srcSize == 16)
                gen(NEON.perm(3, 7, A(), B, Vd));                               // src.hi, dst.hi
            else
            {
                // LODLPS: the 64 bits loaded replace the low half
                fromDst();
                gen(NEON.insElem(8, 0, 0, B, Vd));
            }
            break;

        // Packing with saturation
        case PACKSSWB: gen(NEON.sqxtn(0, 1, A(), Vd));  gen(NEON.sqxtn(1, 1, B, Vd)); break;
        case PACKSSDW: gen(NEON.sqxtn(0, 2, A(), Vd));  gen(NEON.sqxtn(1, 2, B, Vd)); break;
        case PACKUSWB: gen(NEON.sqxtun(0, 1, A(), Vd)); gen(NEON.sqxtun(1, 1, B, Vd)); break;
        case PACKUSDW: gen(NEON.sqxtun(0, 2, A(), Vd)); gen(NEON.sqxtun(1, 2, B, Vd)); break;

        // Horizontal
        case HADDPS: gen(NEON.faddp(0, B, A(), Vd)); break;
        case HADDPD: gen(NEON.faddp(1, B, A(), Vd)); break;
        case PHADDW: gen(NEON.addp(2, B, A(), Vd)); break;
        case PHADDD: gen(NEON.addp(4, B, A(), Vd)); break;
        case HSUBPS, HSUBPD, PHSUBW, PHSUBD, PHADDSW, PHSUBSW:
        {
            const uint es = op == HSUBPD ? 8 : op == HSUBPS || op == PHSUBD ? 4 : 2;
            const reg_t a = A();
            const reg_t Ve = tmpV();
            const reg_t Vo = tmpV();
            gen(NEON.perm(NEON.log2(es), 1, B, a, Ve));                // UZP1: the even lanes
            gen(NEON.perm(NEON.log2(es), 5, B, a, Vo));                // UZP2: the odd lanes
            switch (op)
            {
                case HSUBPS:  gen(NEON.fsub(0, Vo, Ve, Vd)); break;
                case HSUBPD:  gen(NEON.fsub(1, Vo, Ve, Vd)); break;
                case PHSUBW:  gen(NEON.sub(2, Vo, Ve, Vd)); break;
                case PHSUBD:  gen(NEON.sub(4, Vo, Ve, Vd)); break;
                case PHADDSW: gen(NEON.sqadd(2, Vo, Ve, Vd)); break;
                case PHSUBSW: gen(NEON.sqsub(2, Vo, Ve, Vd)); break;
                default: assert(0);
            }
            break;
        }
        case ADDSUBPS, ADDSUBPD:
        {
            // the difference in the even lanes, the sum in the odd ones
            const uint sz = op == ADDSUBPD;
            const reg_t a = A();
            const reg_t Vs = tmpV();
            gen(NEON.fsub(sz, B, a, Vs));
            gen(NEON.fadd(sz, B, a, Vd));
            if (sz)
                gen(NEON.insElem(8, 0, 0, Vs, Vd));
            else
            {
                gen(NEON.insElem(4, 0, 0, Vs, Vd));
                gen(NEON.insElem(4, 2, 2, Vs, Vd));
            }
            break;
        }

        // Multiplications to wider lanes
        case PMULHW, PMULHUW:
        {
            const uint U = op == PMULHUW;
            const reg_t a = A();
            const reg_t Vh = tmpV();
            gen(NEON.mull(U, 0, 2, B, a, Vd));                        // the products of lanes 0 .. 3
            gen(NEON.mull(U, 1, 2, B, a, Vh));                        // of lanes 4 .. 7
            gen(NEON.perm(1, 5, Vh, Vd, Vd));                         // UZP2 .8H: their high halves
            break;
        }
        case PMULHRSW: gen(NEON.sqrdmulh(2, B, A(), Vd)); break;
        case PMULUDQ, PMULDQ:
        {
            // lanes 0 and 2 multiplied to 64 bits
            const uint U = op == PMULUDQ;
            const reg_t a = A();
            const reg_t Va = tmpV();
            const reg_t Vb = tmpV();
            gen(NEON.xtn(0, 4, a, Va));                               // XTN .2S: lanes 0 and 2
            gen(NEON.xtn(0, 4, B, Vb));
            gen(NEON.mull(U, 0, 4, Vb, Va, Vd));
            break;
        }
        case PMADDWD:
        {
            const reg_t a = A();
            const reg_t Vh = tmpV();
            gen(NEON.mull(0, 0, 2, B, a, Vd));
            gen(NEON.mull(0, 1, 2, B, a, Vh));
            gen(NEON.addp(4, Vh, Vd, Vd));
            break;
        }
        case PMADDUBSW:
        {
            // unsigned bytes of dst times signed bytes of src, adjacent products added with saturation
            const reg_t a = A();
            const reg_t Va = tmpV();
            const reg_t Vb = tmpV();
            const reg_t Vp = tmpV();
            gen(NEON.xtl(1, 0, 1, a, Va));
            gen(NEON.xtl(0, 0, 1, B, Vb));
            gen(NEON.mul(2, Vb, Va, Vp));                             // the products of bytes 0 .. 7
            gen(NEON.xtl(1, 1, 1, a, Va));
            gen(NEON.xtl(0, 1, 1, B, Vb));
            gen(NEON.mul(2, Vb, Va, Va));                             // of bytes 8 .. 15
            gen(NEON.perm(1, 1, Va, Vp, Vb));                         // UZP1 .8H: the even products
            gen(NEON.perm(1, 5, Va, Vp, Vp));                         // UZP2 .8H: the odd ones
            gen(NEON.sqadd(2, Vp, Vb, Vd));
            break;
        }
        case PSADBW:
        {
            const reg_t a = A();
            gen(NEON.uabd(1, B, a, Vd));
            gen(NEON.uaddlp(1, Vd, Vd));
            gen(NEON.uaddlp(2, Vd, Vd));
            gen(NEON.uaddlp(4, Vd, Vd));
            break;
        }

        case PSIGNB, PSIGNW, PSIGND:
        {
            const uint es = op == PSIGNB ? 1 : op == PSIGNW ? 2 : 4;
            const reg_t a = A();
            const reg_t Vn = tmpV();
            const reg_t Vz = tmpV();
            gen(NEON.neg(es, a, Vn));
            gen(NEON.cmltz(es, B, Vd));
            gen(NEON.bsl(a, Vn, Vd));                                 // src < 0 ? -dst : dst
            gen(NEON.cmeqz(es, B, Vz));
            gen(NEON.bic(Vz, Vd, Vd));                                // 0 where src is 0
            break;
        }

        // Shuffles
        case SHUFPS:
        {
            ubyte[4] sel = [imm & 3, (imm >> 2) & 3, 4 + ((imm >> 4) & 3), 4 + ((imm >> 6) & 3)];
            shuffle(4, sel);
            break;
        }
        case SHUFPD:
        {
            ubyte[2] sel = [imm & 1, 2 + ((imm >> 1) & 1)];
            shuffle(8, sel);
            break;
        }
        case PSHUFD:
            foreach (i; 0 .. 4)
                gen(NEON.insElem(4, i, (imm >> (i * 2)) & 3, B, Vd));
            break;
        case PSHUFLW:
            gen(NEON.mov(B, Vd));
            foreach (i; 0 .. 4)
                gen(NEON.insElem(2, i, (imm >> (i * 2)) & 3, B, Vd));
            break;
        case PSHUFHW:
            gen(NEON.mov(B, Vd));
            foreach (i; 0 .. 4)
                gen(NEON.insElem(2, 4 + i, 4 + ((imm >> (i * 2)) & 3), B, Vd));
            break;
        case PSHUFB:
        {
            // a byte index with its top bit set selects 0, as does TBL's out of range
            const reg_t a = A();
            const reg_t Vt = tmpV();
            gen(NEON.movi16b(0x8F, Vt));
            gen(NEON.and(Vt, B, Vt));
            gen(NEON.tbl(Vt, a, Vd));
            break;
        }
        case PALIGNR:
        {
            // the bytes of the 32 byte dst:src shifted right by imm
            const reg_t a = A();
            if (imm < 16)
                gen(NEON.ext(imm, a, B, Vd));
            else if (imm < 32)
            {
                const reg_t Vz = tmpV();
                gen(NEON.zero(Vz));
                gen(NEON.ext(imm - 16, Vz, a, Vd));
            }
            else
                gen(NEON.zero(Vd));
            break;
        }
        case MOVDDUP:  gen(NEON.dupElem(8, 0, B, Vd)); break;
        case MOVSLDUP: gen(NEON.perm(2, 2, B, B, Vd)); break;          // TRN1 .4S
        case MOVSHDUP: gen(NEON.perm(2, 6, B, B, Vd)); break;          // TRN2 .4S

        // Blends
        case BLENDPS, BLENDPD, PBLENDW:
        {
            const uint es = op == BLENDPS ? 4 : op == BLENDPD ? 8 : 2;
            fromDst();
            foreach (i; 0 .. 16 / es)
                if (imm & (1 << i))
                    gen(NEON.insElem(es, i, i, B, Vd));
            break;
        }

        case DPPS, DPPD:
        {
            // the products of the lanes in imm's high 4 bits added, into the lanes in its low 4 bits
            const uint sz = op == DPPD;
            const uint lanes = sz ? 2 : 4;
            const reg_t a = A();
            gen(NEON.fmul(sz, B, a, Vd));
            void maskLanes(uint bits)
            {
                ulong mlo, mhi;
                foreach (i; 0 .. lanes)
                {
                    if (!(bits & (1 << i)))
                        continue;
                    const ulong lm = sz ? ~0UL : 0xFFFF_FFFFUL << ((i & 1) * 32);
                    if (i < lanes / 2)
                        mlo |= lm;
                    else
                        mhi |= lm;
                }
                const reg_t Vm = tmpV();
                loadVecConst(cg, cdb, Vm, mlo, mhi, keep);
                gen(NEON.and(Vm, Vd, Vd));
            }
            maskLanes((imm >> 4) & 0xF);
            gen(NEON.faddp(sz, Vd, Vd, Vd));
            if (!sz)
                gen(NEON.faddp(sz, Vd, Vd, Vd));
            maskLanes(imm & 0xF);
            break;
        }

        // Rounding
        case ROUNDPS, ROUNDPD:
            gen(NEON.frint(imm & 4 ? 4 : imm & 3, op == ROUNDPD, B, Vd));
            break;
        case ROUNDSS: scalar(4, (t) { gen(NEON.frint(imm & 4 ? 4 : imm & 3, 0, B, t)); }); break;
        case ROUNDSD: scalar(8, (t) { gen(NEON.frint(imm & 4 ? 4 : imm & 3, 1, B, t)); }); break;

        // Conversions
        case CVTDQ2PS:  gen(NEON.scvtf(0, B, Vd)); break;
        case CVTPS2DQ:  gen(NEON.fcvtns(0, B, Vd)); break;
        case CVTTPS2DQ: gen(NEON.fcvtzs(0, B, Vd)); break;
        case CVTDQ2PD:
            gen(NEON.xtl(0, 0, 4, B, Vd));                            // SXTL .2D
            gen(NEON.scvtf(1, Vd, Vd));
            break;
        case CVTPD2DQ, CVTTPD2DQ:
            gen(op == CVTPD2DQ ? NEON.fcvtns(1, B, Vd) : NEON.fcvtzs(1, B, Vd));
            gen(NEON.xtn(0, 4, Vd, Vd));                              // XTN .2S, the upper half zero
            break;
        case CVTPS2PD: gen(NEON.fcvtl(B, Vd)); break;
        case CVTPD2PS: gen(NEON.fcvtn(B, Vd)); break;
        case CVTSD2SS:
            scalar(4, (t) { gen(NEON.fcvtScalar(0, B, t)); });
            break;
        case CVTSS2SD:
            scalar(8, (t) { gen(NEON.fcvtScalar(1, B, t)); });
            break;
        case CVTSI2SS, CVTSI2SD:
        {
            const uint isD = op == CVTSI2SD;
            if (Rsrc == NOREG)
            {
                ok = false;
                break;
            }
            scalar(isD ? 8 : 4, (t) {
                // SCVTF Sd or Dd,Wn or Xn
                gen(INSTR.scvtf_float_int(srcSize == 8, isD, Rsrc, t));
            });
            break;
        }
        case PMOVSXBW, PMOVSXBD, PMOVSXBQ, PMOVSXWD, PMOVSXWQ, PMOVSXDQ,
             PMOVZXBW, PMOVZXBD, PMOVZXBQ, PMOVZXWD, PMOVZXWQ, PMOVZXDQ:
        {
            uint U, from, to;
            switch (op)
            {
                case PMOVSXBW: U = 0; from = 1; to = 2; break;
                case PMOVSXBD: U = 0; from = 1; to = 4; break;
                case PMOVSXBQ: U = 0; from = 1; to = 8; break;
                case PMOVSXWD: U = 0; from = 2; to = 4; break;
                case PMOVSXWQ: U = 0; from = 2; to = 8; break;
                case PMOVSXDQ: U = 0; from = 4; to = 8; break;
                case PMOVZXBW: U = 1; from = 1; to = 2; break;
                case PMOVZXBD: U = 1; from = 1; to = 4; break;
                case PMOVZXBQ: U = 1; from = 1; to = 8; break;
                case PMOVZXWD: U = 1; from = 2; to = 4; break;
                case PMOVZXWQ: U = 1; from = 2; to = 8; break;
                case PMOVZXDQ: U = 1; from = 4; to = 8; break;
                default: assert(0);
            }
            reg_t s = B;
            for (uint es = from; es < to; es *= 2)
            {
                gen(NEON.xtl(U, 0, es, s, Vd));
                s = Vd;
            }
            break;
        }

        // Loads and moves
        case LODAPS, LODAPD, LODDQA, LODUPS, LODUPD, LODDQU, LDDQU, MOVNTDQA:
            if (Vsrc == NOREG)
                ok = false;
            else
                gen(NEON.mov(B, Vd));
            break;
        case LODSS:
            if (Rsrc != NOREG)
                gen(INSTR.fmov_float_gen(0, 0, 0, 7, Rsrc, Vd));       // FMOV Sd,Wn
            else
                gen(INSTR.fmov(0, B & 31, Vd & 31));                     // FMOV Sd,Sn: the other lanes zero
            break;
        case LODSD:
            if (Rsrc != NOREG)
                gen(INSTR.fmov_float_gen(1, 1, 0, 7, Rsrc, Vd));       // FMOV Dd,Xn
            else
                gen(INSTR.fmov(1, B & 31, Vd & 31));                     // FMOV Dd,Dn
            break;
        case LODD:
            if (Rsrc != NOREG)
                gen(INSTR.fmov_float_gen(0, 0, 0, 7, Rsrc, Vd));       // FMOV Sd,Wn
            else
                gen(INSTR.fmov(0, B & 31, Vd & 31));
            break;
        case LODQ:
            if (Rsrc != NOREG)
                gen(INSTR.fmov_float_gen(1, 1, 0, 7, Rsrc, Vd));       // FMOV Dd,Xn
            else
                gen(INSTR.fmov(1, B & 31, Vd & 31));
            break;
        case LODHPD:
            // the 64 bits of the source into the high half
            fromDst();
            if (Rsrc != NOREG)
                gen(NEON.insGen(8, 1, Rsrc, Vd));
            else
                gen(NEON.insElem(8, 1, 0, B, Vd));
            break;
        case LODLPD:
            fromDst();
            if (Rsrc != NOREG)
                gen(NEON.insGen(8, 0, Rsrc, Vd));
            else
                gen(NEON.insElem(8, 0, 0, B, Vd));
            break;
        case PINSRB, PINSRW, PINSRD:    // also PINSRQ
        {
            const uint es = op == PINSRB ? 1 : op == PINSRW ? 2 : srcSize == 8 ? 8 : 4;
            fromDst();
            if (Rsrc != NOREG)
                gen(NEON.insGen(es, imm & (16 / es - 1), Rsrc, Vd));
            else
                gen(NEON.insElem(es, imm & (16 / es - 1), 0, B, Vd));
            break;
        }
        case INSERTPS:
        {
            const uint from = (imm >> 6) & 3;
            const uint to = (imm >> 4) & 3;
            fromDst();
            gen(NEON.insElem(4, to, Rsrc == NOREG && srcSize == 16 ? from : 0, B, Vd));
            foreach (i; 0 .. 4)
                if (imm & (1 << i))
                    gen(NEON.insGen(4, i, 31, Vd));                     // INS Vd.S[i],WZR
            break;
        }

        default:
            ok = false;
            break;
    }
    if (!ok)
    {
        unsupported(e, op);
        gen(NEON.zero(Vd));
    }
    fixresult(cg, cdb, e, retregs, pretregs);
}

/***********************
 * `__simd_ib(op, v, imm8)`: the shifts by an immediate.
 */
@trusted
private void simdShiftImm(ref CGstate cg, ref CodeBuilder cdb, elem* e, uint op, elem* src, uint imm, ref regm_t pretregs)
{
    regm_t r = INSTR.FLOATREGS;
    codelem(cg, cdb, src, r, true);
    const reg_t Vn = findreg(r);
    regm_t retregs = vecRegs(pretregs, r);
    const reg_t Vd = allocreg(cdb, retregs, e.Ety);

    void shl(uint es)
    {
        if (imm >= es * 8)
            cdb.gen1(NEON.zero(Vd));
        else
            cdb.gen1(NEON.shl(es, imm, Vn, Vd));
    }
    void shr(uint es, uint U)
    {
        if (imm == 0)
            cdb.gen1(NEON.mov(Vn, Vd));
        else if (imm >= es * 8)
        {
            if (U)
                cdb.gen1(NEON.zero(Vd));
            else
                cdb.gen1(NEON.shr(0, es, es * 8, Vn, Vd));
        }
        else
            cdb.gen1(NEON.shr(U, es, imm, Vn, Vd));
    }

    switch (op)
    {
        case PSLLW: shl(2); break;
        case PSLLD: shl(4); break;
        case PSLLQ: shl(8); break;
        case PSRLW: shr(2, 1); break;
        case PSRLD: shr(4, 1); break;
        case PSRLQ: shr(8, 1); break;
        case PSRAW: shr(2, 0); break;
        case PSRAD: shr(4, 0); break;
        case PSLLDQ:
            if (imm >= 16)
                cdb.gen1(NEON.zero(Vd));
            else if (imm == 0)
                cdb.gen1(NEON.mov(Vn, Vd));
            else
            {
                cdb.gen1(NEON.zero(Vd));
                cdb.gen1(NEON.ext(16 - imm, Vn, Vd, Vd));             // zeros, then Vn's low bytes
            }
            break;
        case PSRLDQ:
            if (imm >= 16)
                cdb.gen1(NEON.zero(Vd));
            else if (imm == 0)
                cdb.gen1(NEON.mov(Vn, Vd));
            else
            {
                regm_t m = INSTR.FLOATREGS & ~(r | retregs);
                const reg_t Vz = allocreg(cdb, m, TYfloat4);
                cdb.gen1(NEON.zero(Vz));
                cdb.gen1(NEON.ext(imm, Vz, Vn, Vd));                  // Vn's high bytes, then zeros
            }
            break;
        default:
            unsupported(e, op);
            cdb.gen1(NEON.zero(Vd));
            break;
    }
    fixresult(cg, cdb, e, retregs, pretregs);
}

/***********************
 * Generate code for OPvecsto, `__simd_sto()`, whose tree is
 *  (op1 OPvecsto (op OPparam op2))
 * storing op2 to the memory of op1.
 */
@trusted
void cdneonSimdSto(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)
{
    elem* op1 = e.E1;
    elem* op2 = e.E2.E2;
    elem* eop = e.E2.E1;
    const uint op = cast(uint)el_tolong(eop);
    freenode(eop);
    freenode(e.E2);

    regm_t r = INSTR.FLOATREGS;
    codelem(cg, cdb, op2, r, false);
    reg_t Vs = findreg(r);

    uint sz;
    switch (op)
    {
        case STOSS, STOD:                               sz = 4; break;
        case STOSD, STOQ, STOLPD, STOLPS, STOHPD, STOHPS: sz = 8; break;
        case STOAPS, STOAPD, STODQA, STOUPS, STOUPD, STODQU: sz = 16; break;
        default:
            unsupported(e, op);
            sz = 16;
            break;
    }

    code cs;
    getlvalue(cg, cdb, cs, op1, r, RM.store);
    if (op == STOHPD || op == STOHPS)
    {
        // the high half, moved to the low half of a scratch register
        regm_t m = INSTR.FLOATREGS & ~(r | mask(cs.base) | mask(cs.index));
        const reg_t Vt = allocreg(cdb, m, TYfloat4);
        cdb.gen1(NEON.dupElem(8, 1, Vs, Vt));
        Vs = Vt;
    }
    if (cs.reg != NOREG && !(cs.reg & 32))
    {
        // a general register variable
        getregs(cdb, mask(cs.reg));
        cdb.gen1(INSTR.fmov_float_gen(sz == 8, sz == 8, 0, 6, Vs, cs.reg));  // FMOV Rd,Vs
    }
    else if (cs.reg != NOREG && sz < 16)
    {
        // a float register variable, of the size stored
        getregs(cdb, mask(cs.reg));
        cdb.gen1(INSTR.fmov(sz == 8, Vs & 31, cs.reg & 31));
    }
    else
    {
        if (cs.reg != NOREG)
            getregs(cdb, mask(cs.reg));
        storeToEA(cs, Vs, sz);
        cdb.gen(&cs);
    }
    freenode(op1);
    fixresult(cg, cdb, e, r, pretregs);
}
