/**
 * Target independent operations on 128 bit vectors, as the vectorizers of the
 * code generator through virtual registers make them.
 *
 * An operation is a `uint`: the `VOp`, the log2 of the size of its lanes in bytes,
 * whether it is on the low 64 bits only, and an immediate, a shift amount or lane
 * index. Each target lowers it to its own instructions: `neonEncode` for AArch64.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/vecop.d, backend/vecop.d)
 */

module dmd.backend.vecop;

nothrow:
@safe:
@nogc:
pure:

/// What a vector operation does, on the lanes of its operands a and b
enum VOp : ubyte
{
    none,
    // integer, lane by lane
    add, sub, mul,
    and_, orr, eor, not,        // of the whole vector
    neg,
    smax, smin, umax, umin,
    cmeq, cmgt, cmge, cmhi, cmhs,   // all ones where a op b, else zeros
    cmtst,                      // all ones where a & b is not zero
    shl, ushr, sshr,            // by the immediate
    ushl, sshl,                 // by the signed amount in b's lane, to the right if negative
    // floating point, lane by lane
    fadd, fsub, fmul, fdiv,
    fneg, fabs, fsqrt,
    fcmeq, fcmge, fcmgt,
    scvtf, ucvtf,               // from integers of the lane's size
    fcvtzs, fcvtzu,             // to integers of the lane's size, rounding toward zero
    fcvtms,                     // to integers of the lane's size, rounding toward minus infinity
    // between lane sizes, the size being of the result's lanes
    sxtl, uxtl,                 // the lanes of the low half extended
    sxtl2, uxtl2,               // the lanes of the high half extended
    xtn,                        // the lanes truncated, into the low half, the rest zeros
    // moves
    zero,                       // all zeros
    dupGp,                      // the general register a in every lane
    dupLane,                    // lane imm of a in every lane
    insGp0,                     // the general register a in lane 0, the rest zeros
    lane0Gp,                    // the general register d = lane 0 of a
    laneGp,                     // the general register d = lane imm of a
    zip1, zip2,                 // the lanes of the low (zip1) or high halves of a and b in turn
    uzp1,                       // the even lanes of a, then of b
    // across the lanes, into lane 0, the rest zeros
    addv, smaxv, sminv, umaxv, uminv,
    saddlv, uaddlv,             // the sum, of twice the lanes' size
    addp,                       // the sum of the two 64 bit lanes
}

/// The operation op on lanes of 1 << lg bytes, on the low 64 bits only if half, with the immediate imm
uint vins(VOp op, uint lg, uint imm = 0, bool half = false)
{
    assert(lg < 4 && imm < 256);
    return op | lg << 8 | half << 11 | imm << 16;
}

VOp vopOf(uint v) { return cast(VOp)(v & 0xFF); }
uint vlg(uint v) { return v >> 8 & 7; }
bool vhalf(uint v) { return (v >> 11 & 1) != 0; }
uint vimm(uint v) { return v >> 16 & 0xFF; }

/// v on lanes of 1 << lg bytes
uint withLg(uint v, uint lg) { return v & ~0x700 | lg << 8; }

/// Whether v is the operation op
bool isVOp(uint v, VOp op) { return vopOf(v) == op; }

/// Whether op is an operation on the whole vector, whatever the size of its lanes
bool bitwise(VOp op) { return op == VOp.and_ || op == VOp.orr || op == VOp.eor || op == VOp.not || op == VOp.zero; }

/// Whether op shifts by its immediate
bool shiftByImm(VOp op) { return op == VOp.shl || op == VOp.ushr || op == VOp.sshr; }

/***************************************
 * The AArch64 Advanced SIMD instruction doing v, with its registers 0.
 */
uint neonEncode(uint v)
{
    const lg = vlg(v);
    const uint q = !vhalf(v) << 30;
    const imm = vimm(v);
    // three registers of the same type, the size of the lanes at bit 22
    uint same(uint base) { return base | q | lg << 22; }
    // floating point, the double form with bit 22 set
    uint fp(uint base) { assert(lg >= 2); return base | q | (lg == 3) << 22; }
    uint across(uint opc, bool u) { return 0x0E300800 | q | u << 29 | lg << 22 | opc << 12; }
    uint imm5(uint index) { return ((1 << lg) | index << (lg + 1)) << 16; }

    final switch (vopOf(v))
    {
        case VOp.none:   assert(0);
        case VOp.add:    return same(0x0E208400);
        case VOp.sub:    return same(0x2E208400);
        case VOp.mul:    assert(lg < 3); return same(0x0E209C00);
        case VOp.and_:   return 0x0E201C00 | q;
        case VOp.orr:    return 0x0EA01C00 | q;
        case VOp.eor:    return 0x2E201C00 | q;
        case VOp.not:    return 0x2E205800 | q;
        case VOp.neg:    return same(0x2E20B800);
        case VOp.smax:   assert(lg < 3); return same(0x0E206400);
        case VOp.smin:   assert(lg < 3); return same(0x0E206C00);
        case VOp.umax:   assert(lg < 3); return same(0x2E206400);
        case VOp.umin:   assert(lg < 3); return same(0x2E206C00);
        case VOp.cmeq:   return same(0x2E208C00);
        case VOp.cmgt:   return same(0x0E203400);
        case VOp.cmge:   return same(0x0E203C00);
        case VOp.cmhi:   return same(0x2E203400);
        case VOp.cmhs:   return same(0x2E203C00);
        case VOp.cmtst:  return same(0x0E208C00);
        case VOp.shl:    assert(imm < (8u << lg)); return 0x0F005400 | q | ((8 << lg) + imm) << 16;
        case VOp.ushr:   assert(imm && imm <= (8u << lg)); return 0x2F000400 | q | ((16 << lg) - imm) << 16;
        case VOp.sshr:   assert(imm && imm <= (8u << lg)); return 0x0F000400 | q | ((16 << lg) - imm) << 16;
        case VOp.ushl:   return same(0x2E204400);
        case VOp.sshl:   return same(0x0E204400);
        case VOp.fadd:   return fp(0x0E20D400);
        case VOp.fsub:   return fp(0x0EA0D400);
        case VOp.fmul:   return fp(0x2E20DC00);
        case VOp.fdiv:   return fp(0x2E20FC00);
        case VOp.fneg:   return fp(0x2EA0F800);
        case VOp.fabs:   return fp(0x0EA0F800);
        case VOp.fsqrt:  return fp(0x2EA1F800);
        case VOp.fcmeq:  return fp(0x0E20E400);
        case VOp.fcmge:  return fp(0x2E20E400);
        case VOp.fcmgt:  return fp(0x2EA0E400);
        case VOp.scvtf:  return fp(0x0E21D800);
        case VOp.ucvtf:  return fp(0x2E21D800);
        case VOp.fcvtzs: return fp(0x0EA1B800);
        case VOp.fcvtzu: return fp(0x2EA1B800);
        case VOp.fcvtms: return fp(0x0E21B800);
        // SSHLL/USHLL by 0, of the low or (Q 1) high half
        case VOp.sxtl:   assert(lg); return 0x0F00A400 | (4 << lg) << 16;
        case VOp.uxtl:   assert(lg); return 0x2F00A400 | (4 << lg) << 16;
        case VOp.sxtl2:  assert(lg); return 0x4F00A400 | (4 << lg) << 16;
        case VOp.uxtl2:  assert(lg); return 0x6F00A400 | (4 << lg) << 16;
        case VOp.xtn:    assert(lg < 3); return 0x0E212800 | lg << 22;
        case VOp.zero:   return 0x6F00E400;
        case VOp.dupGp:  return 0x4E000C00 | imm5(0);
        case VOp.dupLane: return 0x4E000400 | imm5(imm);
        case VOp.insGp0:
            assert(lg >= 2);
            return lg == 3 ? 0x9E670000 : 0x1E270000;       // FMOV Dd,Xn or Sd,Wn
        case VOp.lane0Gp:
            assert(lg >= 2);
            return lg == 3 ? 0x9E660000 : 0x1E260000;       // FMOV Xd,Dn or Wd,Sn
        case VOp.laneGp: return 0x0E003C00 | (lg == 3) << 30 | imm5(imm);   // UMOV
        case VOp.zip1:   return same(0x0E003800);
        case VOp.zip2:   return same(0x0E007800);
        case VOp.uzp1:   return same(0x0E001800);
        case VOp.addv:   return across(0x1B, false);
        case VOp.smaxv:  return across(0x0A, false);
        case VOp.sminv:  return across(0x1A, false);
        case VOp.umaxv:  return across(0x0A, true);
        case VOp.uminv:  return across(0x1A, true);
        case VOp.saddlv: return across(0x03, false);
        case VOp.uaddlv: return across(0x03, true);
        case VOp.addp:   assert(lg == 3); return 0x5EF1B800;        // ADDP Dd,Vn.2D
    }
}

/***************************************
 * Whether x86-64 does v with SSE2 (x86/lirx86.d), in a few instructions.
 */
bool sse2Has(uint v)
{
    const lg = vlg(v);
    const imm = vimm(v);
    const op = vopOf(v);
    if (vhalf(v) && op != VOp.zip1)
        return false;
    final switch (op)
    {
        case VOp.none:
            return false;
        case VOp.add, VOp.sub, VOp.and_, VOp.orr, VOp.eor, VOp.not, VOp.neg, VOp.cmeq, VOp.cmtst,
             VOp.zero, VOp.dupGp, VOp.zip1, VOp.zip2:
            return true;
        case VOp.mul:
            return lg == 1 || lg == 2;
        case VOp.smax, VOp.smin, VOp.cmgt, VOp.cmge, VOp.cmhi, VOp.cmhs:
            return lg <= 2;
        case VOp.umax, VOp.umin:
            return lg <= 1;
        case VOp.shl, VOp.ushr:
            return lg >= 1;
        case VOp.sshr:
            return lg == 1 || lg == 2;
        case VOp.ushl, VOp.sshl:
            return false;
        case VOp.fadd, VOp.fsub, VOp.fmul, VOp.fdiv, VOp.fneg, VOp.fabs, VOp.fsqrt,
             VOp.fcmeq, VOp.fcmge, VOp.fcmgt:
            return lg >= 2;
        case VOp.scvtf, VOp.fcvtzs:
            return lg == 2;
        case VOp.ucvtf, VOp.fcvtzu, VOp.fcvtms:
            return false;
        case VOp.sxtl, VOp.uxtl, VOp.sxtl2, VOp.uxtl2:
            return lg >= 1;
        case VOp.xtn:
            return lg <= 2;
        case VOp.dupLane:
            return lg >= 2 || imm == 0;
        case VOp.insGp0, VOp.lane0Gp, VOp.laneGp:
            return lg >= 2;
        case VOp.uzp1:
            return lg == 2;
        case VOp.addv:
            return lg <= 2;
        case VOp.smaxv, VOp.sminv:
            return lg == 1;
        case VOp.umaxv, VOp.uminv:
            return lg == 0;
        case VOp.saddlv, VOp.uaddlv:
            return false;
        case VOp.addp:
            return lg == 3;
    }
}
