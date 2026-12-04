/**
 * x86-64 emission of the code generator through virtual registers (`dmd.backend.arm.lir`).
 *
 * The instructions of the linear intermediate representation are AArch64 like:
 * three operands, flags set only by comparisons. Each is made here as the x86
 * instructions doing the same, with R11 and XMM15, which the register allocator
 * leaves alone, for what needs a register of its own. The comparisons whose flags
 * an x86 instruction would change before they are read are made again by
 * `x86RepairFlags` beforehand.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/x86/lirx86.d, backend/x86/lirx86.d)
 */

module dmd.backend.x86.lirx86;

import core.stdc.stdio;
import core.stdc.string;

import dmd.backend.barray;
import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.cgen : code_orflag, code_orrex, gennop;
import dmd.backend.code;
import dmd.backend.codebuilder;
import dmd.backend.el;
import dmd.backend.global : mask;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;
import dmd.backend.x86.code_x86;
import dmd.backend.x86.cgcod : cgstate;
import dmd.backend.x86.xmm;
import dmd.backend.arm.cod3 : COND;
import dmd.backend.arm.lir;
import dmd.backend.vecop;

nothrow:
@trusted:

private enum ubyte SCR = R11;           // the general register of the instructions here
private enum ubyte XSCR = 15;           // XMM15, the vector register of the instructions here

/// x86 condition codes, as in Jcc 0x70 + cc
private enum CC : ubyte { o, no, b, ae, e, ne, be, a, s, ns, p, np, l, ge, le, g }

/// An AArch64 condition as x86 flags have it: cc, cc and not parity, cc or parity, always or never
private enum XK : ubyte { one, andNP, orP, always, never }
private struct XC { XK kind; CC cc; }

/// What set the flags last
private enum FlagsOf : ubyte { cmp, logic, fcmp }

private __gshared FlagsOf flagsOf;
private __gshared regm_t used;              // the backend's registers written
private __gshared Barray!(code*) labelCode;

/* The x86 condition of AArch64 condition cond, for the flags as they are
 */
private XC xcond(uint cond)
{
    if (cond == COND.al)
        return XC(XK.always);
    if (cond == COND.nv)
        return XC(XK.never);
    if (flagsOf == FlagsOf.fcmp)
    {
        // UCOMIS a,b: unordered ZF PF CF 111, less 001, equal 100, greater 000
        switch (cond)
        {
            case COND.eq: return XC(XK.andNP, CC.e);
            case COND.ne: return XC(XK.orP, CC.ne);
            case COND.mi, COND.cc: return XC(XK.andNP, CC.b);
            case COND.ls: return XC(XK.andNP, CC.be);
            case COND.hi: return XC(XK.orP, CC.a);
            case COND.pl, COND.cs: return XC(XK.orP, CC.ae);
            case COND.gt: return XC(XK.one, CC.a);
            case COND.ge: return XC(XK.one, CC.ae);
            case COND.lt: return XC(XK.one, CC.b);
            case COND.le: return XC(XK.one, CC.be);
            case COND.vs: return XC(XK.one, CC.p);
            case COND.vc: return XC(XK.one, CC.np);
            default: assert(0);
        }
    }
    if (flagsOf == FlagsOf.logic)
    {
        // TST leaves C clear, which TEST has as CF clear, the other way around
        switch (cond)
        {
            case COND.cs, COND.hi: return XC(XK.never);
            case COND.cc, COND.ls: return XC(XK.always);
            default: break;
        }
    }
    static immutable CC[14] map = [
        CC.e, CC.ne, CC.ae, CC.b, CC.s, CC.ns, CC.o, CC.no, CC.a, CC.be, CC.ge, CC.l, CC.g, CC.le ];
    return XC(XK.one, map[cond]);
}

private XC invert(XC c)
{
    final switch (c.kind)
    {
        case XK.one:    return XC(XK.one, cast(CC)(c.cc ^ 1));
        case XK.andNP:  return XC(XK.orP, cast(CC)(c.cc ^ 1));
        case XK.orP:    return XC(XK.andNP, cast(CC)(c.cc ^ 1));
        case XK.always: return XC(XK.never);
        case XK.never:  return XC(XK.always);
    }
}

/******************************* Encoding helpers ******************************/

@trusted
private ubyte G(Reg r)
{
    const p = pr(r);
    assert(p < 16);
    return cast(ubyte)p;
}

@trusted
private ubyte X(Reg r)
{
    const p = pr(r);
    assert(p >= 32 && p < 48);
    return cast(ubyte)(p - 32);
}

private void defG(uint r) { used |= mask(cast(reg_t)r); }
private void defX(uint x) { used |= mask(cast(reg_t)(XMM0 + x)); }

/// op reg,rm with both registers, REX.W if w
@trusted
private void rr(ref CodeBuilder cdb, opcode_t op, uint reg, uint rm, bool w)
{
    cdb.gen2(op, modregxrmx(3, reg, rm));
    if (w)
        code_orrex(cdb.last(), REX_W);
}

/// op reg,rm on byte registers: SPL, BPL, SIL and DIL need a REX prefix
@trusted
private void rrByte(ref CodeBuilder cdb, opcode_t op, uint reg, uint rm, bool regIsByte, bool rmIsByte)
{
    cdb.gen2(op, modregxrmx(3, reg, rm));
    if (regIsByte && reg >= 4 && reg < 8 || rmIsByte && rm >= 4 && rm < 8)
        code_orrex(cdb.last(), REX);
}

/// op rm,imm32 (/ext), REX.W if w
@trusted
private void ri(ref CodeBuilder cdb, opcode_t op, uint ext, uint rm, long imm, bool w)
{
    cdb.genc2(op, modregrmx(3, ext, rm), cast(targ_size_t)imm);
    if (w)
        code_orrex(cdb.last(), REX_W);
}

/// MOV d,a of 64 (or 32) bits
private void movGG(ref CodeBuilder cdb, uint d, uint a, bool w = true)
{
    if (d != a || !w)
        rr(cdb, 0x8B, d, a, w);
    defG(d);
}

/// MOVAPS d,a
private void movXX(ref CodeBuilder cdb, uint d, uint a)
{
    if (d != a)
        rr(cdb, 0x0F28, d, a, false);
    defX(d);
}

/// MOV d,imm of size sz
@trusted
private void movImm(ref CodeBuilder cdb, uint d, long imm, uint sz)
{
    if (sz <= 4 || cast(ulong)imm <= uint.max)
        cdb.genc2(0xB8 + (d & 7), (d & 8) << 13, cast(uint)imm);                     // MOV d32,imm32
    else if (imm == cast(int)imm)
        ri(cdb, 0xC7, 0, d, imm, true);                                             // MOV d64,simm32
    else
        cdb.genc2(0xB8 + (d & 7), REX_W << 16 | (d & 8) << 13, cast(targ_size_t)imm);   // MOV d64,imm64
    defG(d);
}

/// SSE op with xmm registers, reg and rm 0 .. 15, w for REX.W
@trusted
private void xx(ref CodeBuilder cdb, opcode_t op, uint reg, uint rm, bool w = false)
{
    cdb.gen2(op, modregxrmx(3, reg, rm));
    if (w)
        code_orrex(cdb.last(), REX_W);
}

/* Fill in the effective address of cs as [base + disp]
 */
@trusted
private void eaBase(ref code cs, uint base, long disp)
{
    assert(disp == cast(int)disp);
    cs.Iflags = cast(CF)0;
    cs.Irex = 0;
    if ((base & 7) == 4)
    {
        cs.Irm = modregrm(2, 0, 4);
        cs.Isib = modregrm(0, 4, base & 7);
    }
    else
        cs.Irm = modregrm(2, 0, base & 7);
    if (base & 8)
        cs.Irex |= REX_B;
    cs.IFL1 = FL.const_;
    cs.IEV1.Vpointer = cast(targ_size_t)disp;
}

/* [base + index * (1 << scale) + disp]
 */
@trusted
private void eaIndex(ref code cs, uint base, uint index, uint scale, long disp)
{
    assert(disp == cast(int)disp && (index & 15) != 4);
    cs.Iflags = cast(CF)0;
    cs.Irex = 0;
    cs.Irm = modregrm(2, 0, 4);
    cs.Isib = modregrm(scale, index & 7, base & 7);
    if (base & 8)
        cs.Irex |= REX_B;
    if (index & 8)
        cs.Irex |= REX_X;
    cs.IFL1 = FL.const_;
    cs.IEV1.Vpointer = cast(targ_size_t)disp;
}

/* [sym + off]: a local in the frame, or static memory reached relative to RIP
 */
@trusted
private void eaSym(ref code cs, Symbol* s, long off)
{
    cs.Iflags = CF.off;
    cs.Irex = 0;
    cs.IFL1 = s.Sfl;
    cs.IEV1.Vsym = s;
    cs.IEV1.Voffset = cast(targ_size_t)off;
    if (isStatic(s))
    {
        cs.Irm = modregrm(0, 0, BPRM);         // disp32[RIP]
        if (cs.IFL1 == FL.func)
            cs.IFL1 = FL.extern_;
    }
    else
    {
        cs.Irm = modregrm(2, 0, BPRM);
        s.Sflags |= SFLread;
        if (s.Sfl == FL.para)
            cgstate.refparam = true;
        else
            cgstate.reflocal = true;
    }
}

/// The register field of cs's ModRM set to reg
private void setReg(ref code cs, uint reg)
{
    cs.Irm |= modregrm(0, reg & 7, 0);
    if (reg & 8)
        cs.Irex |= REX_R;
}

/* The effective address of memory instruction i: [a + imm], [a + b << scale] or sym + imm,
 * with base and index the registers of its address
 */
@trusted
private void eaOf(ref CodeBuilder cdb, ref code cs, ref LIns i, Reg base, Reg index)
{
    if (i.sym)
    {
        eaSym(cs, i.sym, i.imm);
        return;
    }
    const b = G(base);
    if (!index)
    {
        eaBase(cs, b, i.imm);
        return;
    }
    uint x = G(index);
    // an index of 32 bits extended, as AArch64 UXTW and SXTW have it
    if (i.cond == 2 /* Extend.UXTW */)
    {
        rr(cdb, 0x8B, SCR, x, false);              // MOV R11d,x32
        x = SCR;
    }
    else if (i.cond == 7 /* Extend.SXTW */)
    {
        rr(cdb, 0x63, SCR, x, true);               // MOVSXD R11,x32
        x = SCR;
    }
    const scale = i.flags & F.scaled ? (i.sz == 1 ? 0 : i.sz == 2 ? 1 : i.sz == 4 ? 2 : i.sz == 8 ? 3 : 4) : 0;
    if (scale == 4)
    {
        // 16 bytes: index * 16 in R11
        if (x != SCR)
            movGG(cdb, SCR, x);
        ri(cdb, 0xC1, 4, SCR, 4, true);            // SHL R11,4
        eaIndex(cs, b, SCR, 0, 0);
        return;
    }
    eaIndex(cs, b, x, scale, 0);
}

/// Jcc (or JMP for always) to target code, of the label or block
@trusted
private void jcc(ref CodeBuilder cdb, XK kind, CC cc, FL fl, void* target)
{
    void j(opcode_t op)
    {
        code cs;
        cs.Iop = op;
        cs.Iflags = op == JMP ? cast(CF)0 : CF.jmp16;
        cs.IFL2 = fl;
        cs.IEV2.Vblock = cast(block*)target;
        if (fl == FL.code)
            (cast(code*)target).Iflags |= CF.targ;
        cdb.gen(&cs);
    }
    final switch (kind)
    {
        case XK.one:
            j(0x70 + cc);
            break;
        case XK.always:
            j(JMP);
            break;
        case XK.never:
            break;
        case XK.andNP:
        {
            code* skip = gennop(null);
            jcc(cdb, XK.one, CC.p, FL.code, skip);
            j(0x70 + cc);
            cdb.append(skip);
            break;
        }
        case XK.orP:
            j(0x70 + CC.p);
            j(0x70 + cc);
            break;
    }
}

/* Make what moves into d in moveIfTrue happen only where c holds
 */
@trusted
private void ifCond(ref CodeBuilder cdb, XC c, scope void delegate() nothrow moveIfTrue)
{
    if (c.kind == XK.never)
        return;
    if (c.kind == XK.always)
    {
        moveIfTrue();
        return;
    }
    code* skip = gennop(null);
    jcc(cdb, invert(c).kind, invert(c).cc, FL.code, skip);
    moveIfTrue();
    cdb.append(skip);
}

/******************************* Emission ******************************/

/***************************************
 * Write the code of the function's instructions to the blocks' Bcode.
 */
@trusted
void emitX86(ref CGstate cg)
{
    labelCode.setLength(nlabels);
    foreach (ref c; labelCode[])
        c = gennop(null);
    used = 0;
    flagsOf = FlagsOf.cmp;
    cg.needframe = true;
    foreach (bi, b; blocks[])
    {
        CodeBuilder cdb;
        cdb.ctor();
        uint lastLoc;
        foreach (n; blockStart[bi] .. blockStart[bi + 1])
        {
            LIns* i = &ins[n];
            if (i.loc && i.loc != lastLoc && i.op != LOp.nop && i.op != LOp.label)
            {
                cdb.genlinnum(locs[i.loc]);
                lastLoc = i.loc;
            }
            emitOne(cdb, *i);
        }
        b.Bcode = cdb.finish();
    }
    labelCode.setLength(0);
    /* the callee saved registers used are saved by the prolog; the XMM registers are
     * all caller saved, and the backend has XMM8 .. XMM15 as other registers
     */
    cg.mfuncreg &= ~(used & 0xFFFF);
}

@trusted
private void emitOne(ref CodeBuilder cdb, ref LIns i)
{
    const bool w = i.sz == 8;

    switch (i.op)
    {
        case LOp.nop:
            break;

        case LOp.label:
            assert(i.cond == LabelMark.none);
            cdb.append(labelCode[i.target]);
            break;

        case LOp.copy:
        {
            const d = pr(i.d), a = pr(i.a);
            if (d < 32 && a < 32)
                movGG(cdb, d, a);
            else if (d >= 32 && a >= 32)
                movXX(cdb, d - 32, a - 32);
            else if (d >= 32)
            {
                xx(cdb, LODD, d - 32, a, i.sz == 8 || i.sz == 16);  // MOVD/MOVQ xmm,r
                defX(d - 32);
            }
            else
            {
                xx(cdb, STOD, a - 32, d, i.sz == 8 || i.sz == 16);  // MOVD/MOVQ r,xmm
                defG(d);
            }
            break;
        }

        case LOp.movi:
            movImm(cdb, G(i.d), i.sz == 4 ? cast(uint)i.imm : i.imm, i.sz);
            break;

        case LOp.fmovi:
        {
            const d = X(i.d);
            if (i.imm == 0)
                xx(cdb, XORPS, d, d);
            else
            {
                movImm(cdb, SCR, i.sz == 4 ? cast(uint)i.imm : i.imm, i.sz);
                xx(cdb, LODD, d, SCR, i.sz == 8);
            }
            defX(d);
            break;
        }

        case LOp.add, LOp.sub, LOp.and_, LOp.orr, LOp.eor:
        {
            const d = G(i.d), a = G(i.a);
            uint b = G(i.b);
            if (i.flags & F.shifted && i.imm)
            {
                movGG(cdb, SCR, b);
                // LSL, LSR, ASR, ROR: SHL, SHR, SAR, ROR
                static immutable ubyte[4] ext = [4, 5, 7, 1];
                ri(cdb, 0xC1, ext[i.cond & 3], SCR, i.imm, w);
                b = SCR;
            }
            const opcode_t op = i.op == LOp.add ? 0x01 : i.op == LOp.sub ? 0x29 :
                                i.op == LOp.and_ ? 0x21 : i.op == LOp.orr ? 0x09 : 0x31;
            binop(cdb, op, d, a, b, i.op != LOp.sub, w);
            break;
        }

        case LOp.mul:
        {
            const d = G(i.d), a = G(i.a), b = G(i.b);
            // IMUL d,rm is d = d * rm
            if (d == a)
                rr(cdb, 0x0FAF, d, b, w);
            else if (d == b)
                rr(cdb, 0x0FAF, d, a, w);
            else
            {
                movGG(cdb, d, a, w);
                rr(cdb, 0x0FAF, d, b, w);
            }
            defG(d);
            break;
        }

        case LOp.madd, LOp.msub:
        {
            // d = c +- a * b
            const d = G(i.d), a = G(i.a), b = G(i.b), c = G(i.c);
            movGG(cdb, SCR, a, w);
            rr(cdb, 0x0FAF, SCR, b, w);
            if (i.op == LOp.madd)
                binop(cdb, 0x01, d, c, SCR, true, w);
            else
                binop(cdb, 0x29, d, c, SCR, false, w);
            break;
        }

        case LOp.sdiv, LOp.udiv:
        {
            const d = G(i.d), a = G(i.a);
            uint b = G(i.b);
            if (b == AX || b == DX)
            {
                movGG(cdb, SCR, b);
                b = SCR;
            }
            if (a != AX)
                movGG(cdb, AX, a, w);
            if (i.op == LOp.sdiv)
            {
                cdb.gen1(0x99);                     // CDQ or CQO
                if (w)
                    code_orrex(cdb.last(), REX_W);
            }
            else
                rr(cdb, 0x31, DX, DX, false);       // XOR EDX,EDX
            cdb.gen2(0xF7, modregrmx(3, i.op == LOp.sdiv ? 7 : 6, b));     // IDIV/DIV b
            if (w)
                code_orrex(cdb.last(), REX_W);
            defG(AX);
            defG(DX);
            movGG(cdb, d, AX, w);
            break;
        }

        case LOp.umulh, LOp.smulh:
        {
            const d = G(i.d), a = G(i.a);
            uint b = G(i.b);
            if (b == AX || b == DX)
            {
                movGG(cdb, SCR, b);
                b = SCR;
            }
            if (a != AX)
                movGG(cdb, AX, a);
            cdb.gen2(0xF7, modregrmx(3, i.op == LOp.umulh ? 4 : 5, b));    // MUL/IMUL b
            code_orrex(cdb.last(), REX_W);
            defG(AX);
            defG(DX);
            movGG(cdb, d, DX);
            break;
        }

        case LOp.lslv, LOp.lsrv, LOp.asrv, LOp.rorv:
        {
            const d = G(i.d), a = G(i.a), b = G(i.b);
            assert(d != CX);
            const ext = i.op == LOp.lslv ? 4 : i.op == LOp.lsrv ? 5 : i.op == LOp.asrv ? 7 : 1;
            if (b == CX)
                movGG(cdb, d, a, w);
            else
            {
                movGG(cdb, SCR, b);
                movGG(cdb, d, a, w);
                movGG(cdb, CX, SCR);
            }
            cdb.gen2(0xD3, modregrmx(3, ext, d));
            if (w)
                code_orrex(cdb.last(), REX_W);
            defG(CX);
            defG(d);
            break;
        }

        case LOp.addi, LOp.subi:
        {
            const d = G(i.d), a = G(i.a);
            const long imm = i.op == LOp.subi ? -i.imm : i.imm;
            if (d == a)
                ri(cdb, 0x81, 0, d, imm, w);                   // ADD d,imm
            else
            {
                code cs;
                eaBase(cs, a, imm);
                cs.Iop = LEA;
                setReg(cs, d);
                if (w)
                    cs.Irex |= REX_W;
                cdb.gen(&cs);
            }
            defG(d);
            break;
        }

        case LOp.lsli, LOp.lsri, LOp.asri, LOp.rori:
        {
            const d = G(i.d), a = G(i.a);
            movGG(cdb, d, a, w);
            const ext = i.op == LOp.lsli ? 4 : i.op == LOp.lsri ? 5 : i.op == LOp.asri ? 7 : 1;
            ri(cdb, 0xC1, ext, d, i.imm & (w ? 63 : 31), w);
            break;
        }

        case LOp.andi, LOp.orri, LOp.eori:
        {
            const d = G(i.d), a = G(i.a);
            const ext = i.op == LOp.andi ? 4 : i.op == LOp.orri ? 1 : 6;
            const long imm = w ? i.imm : cast(int)cast(uint)i.imm;
            if (w && imm != cast(int)imm)
            {
                movImm(cdb, SCR, imm, 8);
                const opcode_t op = i.op == LOp.andi ? 0x21 : i.op == LOp.orri ? 0x09 : 0x31;
                binop(cdb, op, d, a, SCR, true, w);
                break;
            }
            movGG(cdb, d, a, w);
            ri(cdb, 0x81, ext, d, imm, w);
            break;
        }

        case LOp.bfi:
        {
            // d = a with the width bits of it from lsb replaced by the low bits of b
            const d = G(i.d), a = G(i.a), b = G(i.b);
            const lsb = cast(uint)i.imm & 0xFF, width = cast(uint)(i.imm >> 8);
            movGG(cdb, SCR, b);
            if (width < 64)
            {
                ri(cdb, 0xC1, 4, SCR, 64 - width, true);          // SHL R11,64-width
                ri(cdb, 0xC1, 5, SCR, 64 - width - lsb, true);    // SHR R11,64-width-lsb
                movGG(cdb, d, a);
                if (lsb)
                    ri(cdb, 0xC1, 1, d, lsb, true);               // ROR d,lsb
                ri(cdb, 0xC1, 5, d, width, true);                 // SHR d,width
                ri(cdb, 0xC1, 4, d, width, true);                 // SHL d,width
                if (lsb)
                    ri(cdb, 0xC1, 0, d, lsb, true);               // ROL d,lsb
                rr(cdb, 0x09, SCR, d, true);                      // OR d,R11
            }
            else
                movGG(cdb, d, SCR);
            break;
        }

        case LOp.neg, LOp.mvn:
        {
            const d = G(i.d), a = G(i.a);
            movGG(cdb, d, a, w);
            cdb.gen2(0xF7, modregrmx(3, i.op == LOp.neg ? 3 : 2, d));
            if (w)
                code_orrex(cdb.last(), REX_W);
            break;
        }

        case LOp.sext, LOp.zext:
        {
            const d = G(i.d), a = G(i.a);
            const from = cast(uint)i.imm;
            if (from >= 64 || from >= 32 && !w)
                movGG(cdb, d, a, w);
            else if (from == 32)
            {
                if (i.op == LOp.sext)
                    rr(cdb, 0x63, d, a, true);          // MOVSXD d,a32
                else
                    rr(cdb, 0x8B, d, a, false);         // MOV d32,a32
            }
            else
            {
                assert(from == 8 || from == 16);
                const opcode_t op = i.op == LOp.sext ? (from == 8 ? MOVSXb : MOVSXw) : (from == 8 ? MOVZXb : MOVZXw);
                rrByte(cdb, op, d, a, false, from == 8);
                if (w && i.op == LOp.sext)
                    code_orrex(cdb.last(), REX_W);
            }
            defG(d);
            break;
        }

        case LOp.cmp:
        {
            uint b = G(i.b);
            if (i.flags & F.shifted && i.imm)
            {
                movGG(cdb, SCR, b);
                static immutable ubyte[4] ext = [4, 5, 7, 1];
                ri(cdb, 0xC1, ext[i.cond & 3], SCR, i.imm, w);
                b = SCR;
            }
            rr(cdb, 0x39, b, G(i.a), w);                // CMP a,b
            code_orflag(cdb.last(), CF.psw);
            flagsOf = FlagsOf.cmp;
            break;
        }

        case LOp.cmpi:
            ri(cdb, 0x81, 7, G(i.a), w ? i.imm : cast(int)cast(uint)i.imm, w);
            code_orflag(cdb.last(), CF.psw);
            flagsOf = FlagsOf.cmp;
            break;

        case LOp.tsti:
        {
            const long imm = w ? i.imm : cast(int)cast(uint)i.imm;
            if (imm == cast(int)imm)
                ri(cdb, 0xF7, 0, G(i.a), imm, w);       // TEST a,imm
            else
            {
                movImm(cdb, SCR, imm, 8);
                rr(cdb, 0x85, SCR, G(i.a), true);
            }
            code_orflag(cdb.last(), CF.psw);
            flagsOf = FlagsOf.logic;
            break;
        }

        case LOp.ccmp, LOp.ccmpi:
        {
            // where cond holds the comparison, else the flags of NZCV imm & 15
            const c = xcond(i.cond);
            code* other = gennop(null);
            code* done = gennop(null);
            const inv = invert(c);
            jcc(cdb, inv.kind, inv.cc, FL.code, other);
            if (i.op == LOp.ccmp)
                rr(cdb, 0x39, G(i.b), G(i.a), w);
            else
                ri(cdb, 0x81, 7, G(i.a), i.imm >> 4, w);
            jcc(cdb, XK.always, CC.o, FL.code, done);
            cdb.append(other);
            // PUSH flags; POPFQ, with N, Z, C (as not CF) and V of nzcv
            const nzcv = cast(uint)i.imm & 15;
            const uint fl = 0x202 | (nzcv & 8 ? 0x80 : 0) | (nzcv & 4 ? 0x40 : 0) | (nzcv & 2 ? 0 : 1) |
                            (nzcv & 1 ? 0x800 : 0);
            cdb.genc2(0x68, 0, fl);                     // PUSH imm32
            cdb.gen1(0x9D);                             // POPFQ
            cdb.append(done);
            flagsOf = FlagsOf.cmp;
            break;
        }

        case LOp.cset:
        {
            const d = G(i.d);
            const c = xcond(i.cond);
            if (c.kind == XK.one)
            {
                rrByte(cdb, 0x0F90 + c.cc, 0, d, false, true);      // SETcc d8
                rrByte(cdb, MOVZXb, d, d, false, true);             // MOVZX d32,d8
            }
            else
            {
                movImm(cdb, d, 0, 4);
                ifCond(cdb, c, () { movImm(cdb, d, 1, 4); });
            }
            defG(d);
            break;
        }

        case LOp.csel:
        {
            // d = cond ? a : b, or b + 1, ~b, -b for imm 1, 2, 3
            const d = G(i.d), b = G(i.b);
            uint a = G(i.a);
            const c = xcond(i.cond);
            if (d == a && i.imm == 0 && c.kind == XK.one)
            {
                rr(cdb, 0x0F40 + (c.cc ^ 1), d, b, w);              // CMOVncc d,b
                defG(d);
                break;
            }
            if (d == a)
            {
                movGG(cdb, SCR, a);
                a = SCR;
            }
            // d = the value if not cond, without changing the flags
            final switch (cast(uint)i.imm & 3)
            {
                case 0:
                    movGG(cdb, d, b, w);
                    break;
                case 1:
                {
                    code cs;
                    eaBase(cs, b, 1);
                    cs.Iop = LEA;
                    setReg(cs, d);
                    if (w)
                        cs.Irex |= REX_W;
                    cdb.gen(&cs);
                    break;
                }
                case 2:
                case 3:
                    if (i.imm == 3)
                    {
                        // -b is ~(b - 1)
                        code cs;
                        eaBase(cs, b, -1);
                        cs.Iop = LEA;
                        setReg(cs, d);
                        if (w)
                            cs.Irex |= REX_W;
                        cdb.gen(&cs);
                    }
                    else
                        movGG(cdb, d, b, w);
                    cdb.gen2(0xF7, modregrmx(3, 2, d));            // NOT d
                    if (w)
                        code_orrex(cdb.last(), REX_W);
                    break;
            }
            if (c.kind == XK.one)
                rr(cdb, 0x0F40 + c.cc, d, a, w);                    // CMOVcc d,a
            else
                ifCond(cdb, c, () { movGG(cdb, d, a, w); });
            defG(d);
            break;
        }

        case LOp.fcsel:
        {
            const d = X(i.d), b = X(i.b);
            uint a = X(i.a);
            const c = xcond(i.cond);
            if (d == a)
            {
                movXX(cdb, XSCR, a);
                a = XSCR;
            }
            movXX(cdb, d, b);
            ifCond(cdb, c, () { movXX(cdb, d, a); });
            defX(d);
            break;
        }

        case LOp.fadd, LOp.fsub, LOp.fmul, LOp.fdiv:
        {
            const opcode_t base = i.sz == 4 ? 0xF30F00 : 0xF20F00;
            const ubyte o = i.op == LOp.fadd ? 0x58 : i.op == LOp.fsub ? 0x5C : i.op == LOp.fmul ? 0x59 : 0x5E;
            const d = X(i.d), a = X(i.a), b = X(i.b);
            const comm = i.op == LOp.fadd || i.op == LOp.fmul;
            if (d == a)
                xx(cdb, base | o, d, b);
            else if (d == b && comm)
                xx(cdb, base | o, d, a);
            else if (d == b)
            {
                movXX(cdb, XSCR, b);
                movXX(cdb, d, a);
                xx(cdb, base | o, d, XSCR);
            }
            else
            {
                movXX(cdb, d, a);
                xx(cdb, base | o, d, b);
            }
            defX(d);
            break;
        }

        case LOp.fneg, LOp.fabs:
        {
            const d = X(i.d), a = X(i.a);
            const bool dbl = i.sz == 8;
            const long m = i.op == LOp.fneg ? (dbl ? long.min : 0x8000_0000L)
                                            : (dbl ? long.max : 0x7FFF_FFFFL);
            movImm(cdb, SCR, m, dbl ? 8 : 4);
            xx(cdb, LODD, XSCR, SCR, dbl);
            movXX(cdb, d, a);
            xx(cdb, i.op == LOp.fneg ? XORPS : ANDPS, d, XSCR);
            defX(d);
            break;
        }

        case LOp.fsqrt:
        {
            const d = X(i.d), a = X(i.a);
            xx(cdb, i.sz == 4 ? 0xF30F51 : 0xF20F51, d, a);
            defX(d);
            break;
        }

        case LOp.fcmp, LOp.fcmpz:
        {
            const a = X(i.a);
            uint b;
            if (i.op == LOp.fcmpz)
            {
                xx(cdb, XORPS, XSCR, XSCR);
                b = XSCR;
            }
            else
                b = X(i.b);
            xx(cdb, i.sz == 4 ? 0x0F2E : 0x660F2E, a, b);           // UCOMISS/UCOMISD a,b
            code_orflag(cdb.last(), CF.psw);
            flagsOf = FlagsOf.fcmp;
            break;
        }

        case LOp.scvtf, LOp.ucvtf:
        {
            // d = float a, sz the float size, imm the integer size
            const d = X(i.d), a = G(i.a);
            const opcode_t cvt = i.sz == 4 ? 0xF30F2A : 0xF20F2A;   // CVTSI2SS/CVTSI2SD
            xx(cdb, XORPS, d, d);
            if (i.op == LOp.scvtf)
                xx(cdb, cvt, d, a, i.imm == 8);
            else if (i.imm == 4)
            {
                rr(cdb, 0x8B, SCR, a, false);                       // MOV R11d,a32
                xx(cdb, cvt, d, SCR, true);
            }
            else
            {
                // as signed if the top bit is clear, else of the half, rounded to odd, doubled
                code* big = gennop(null);
                code* done = gennop(null);
                rr(cdb, 0x85, a, a, true);                          // TEST a,a
                jcc(cdb, XK.one, CC.s, FL.code, big);
                xx(cdb, cvt, d, a, true);
                jcc(cdb, XK.always, CC.o, FL.code, done);
                cdb.append(big);
                movGG(cdb, SCR, a);
                cdb.gen2(0xD1, modregrmx(3, 5, SCR));               // SHR R11,1
                code_orrex(cdb.last(), REX_W);
                code* even = gennop(null);
                jcc(cdb, XK.one, CC.ae, FL.code, even);              // JNC
                ri(cdb, 0x83, 1, SCR, 1, true);                     // OR R11,1
                cdb.append(even);
                xx(cdb, cvt, d, SCR, true);
                xx(cdb, i.sz == 4 ? 0xF30F58 : 0xF20F58, d, d);     // ADDSS/ADDSD d,d
                cdb.append(done);
            }
            defX(d);
            break;
        }

        case LOp.fcvtzs:
        {
            const d = G(i.d), a = X(i.a);
            xx(cdb, i.imm == 4 ? 0xF30F2C : 0xF20F2C, d, a, w);    // CVTTSS2SI/CVTTSD2SI
            defG(d);
            break;
        }

        case LOp.fcvtzu:
        {
            const d = G(i.d), a = X(i.a);
            const opcode_t cvt = i.imm == 4 ? 0xF30F2C : 0xF20F2C;
            if (!w)
            {
                xx(cdb, cvt, d, a, true);       // of 64 bits, the low 32 of which are the result
                rr(cdb, 0x8B, d, d, false);
                defG(d);
                break;
            }
            // at or above 2^63: converted less 2^63, then the top bit set
            const bool flt = i.imm == 4;
            movImm(cdb, SCR, flt ? 0x5F00_0000 : 0x43E0_0000_0000_0000, flt ? 4 : 8);
            xx(cdb, LODD, XSCR, SCR, !flt);
            xx(cdb, flt ? 0x0F2E : 0x660F2E, a, XSCR);             // UCOMIS a,2^63
            code* big = gennop(null);
            code* done = gennop(null);
            jcc(cdb, XK.one, CC.ae, FL.code, big);
            xx(cdb, cvt, d, a, true);
            jcc(cdb, XK.always, CC.o, FL.code, done);
            cdb.append(big);
            xx(cdb, flt ? 0xF30F5C : 0xF20F5C, XSCR, a);           // XSCR = 2^63 - a
            xx(cdb, cvt, d, XSCR, true);
            cdb.gen2(0xF7, modregrmx(3, 3, d));                     // NEG d
            code_orrex(cdb.last(), REX_W);
            cdb.genc2(0x0FBA, modregrmx(3, 7, d), 63);              // BTC d,63
            code_orrex(cdb.last(), REX_W);
            cdb.append(done);
            defG(d);
            break;
        }

        case LOp.fcvt:
        {
            const d = X(i.d), a = X(i.a);
            xx(cdb, i.sz == 8 ? 0xF30F5A : 0xF20F5A, d, a);       // CVTSS2SD/CVTSD2SS
            defX(d);
            break;
        }

        case LOp.ld:
        {
            code cs;
            eaOf(cdb, cs, i, i.a, i.b);
            const p = pr(i.d);
            if (p >= 32)
            {
                const d = p - 32;
                cs.Iop = i.sz == 4 ? 0xF30F10 : i.sz == 8 ? 0xF20F10 : 0x0F10;  // MOVSS/MOVSD/MOVUPS
                setReg(cs, d);
                cdb.gen(&cs);
                defX(d);
                break;
            }
            const signed = (i.flags & F.signed) != 0;
            const toX = (i.flags & F.toX) != 0;
            switch (i.sz)
            {
                case 1: cs.Iop = signed ? MOVSXb : MOVZXb; if (signed && toX) cs.Irex |= REX_W; break;
                case 2: cs.Iop = signed ? MOVSXw : MOVZXw; if (signed && toX) cs.Irex |= REX_W; break;
                case 4:
                    if (signed && toX)
                    {
                        cs.Iop = 0x63;                  // MOVSXD
                        cs.Irex |= REX_W;
                    }
                    else
                        cs.Iop = 0x8B;
                    break;
                case 8: cs.Iop = 0x8B; cs.Irex |= REX_W; break;
                default: assert(0);
            }
            setReg(cs, p);
            cdb.gen(&cs);
            defG(p);
            break;
        }

        case LOp.st:
        {
            code cs;
            eaOf(cdb, cs, i, i.b, i.c);
            const p = pr(i.a);
            if (p >= 32)
            {
                cs.Iop = i.sz == 4 ? 0xF30F11 : i.sz == 8 ? 0xF20F11 : 0x0F11;
                setReg(cs, p - 32);
                cdb.gen(&cs);
                break;
            }
            switch (i.sz)
            {
                case 1:
                    cs.Iop = 0x88;
                    if (p >= 4 && p < 8)
                        cs.Irex |= REX;
                    break;
                case 2: cs.Iop = 0x89; cs.Iflags |= CF.opsize; break;
                case 4: cs.Iop = 0x89; break;
                case 8: cs.Iop = 0x89; cs.Irex |= REX_W; break;
                default: assert(0);
            }
            setReg(cs, p);
            cdb.gen(&cs);
            break;
        }

        case LOp.ldp, LOp.stp:
        {
            // d, c = [a + imm], [a + imm + sz]; [b + imm], [b + imm + sz] = a, c
            LIns one = i;
            one.op = i.op == LOp.ldp ? LOp.ld : LOp.st;
            one.c = noReg;
            LIns two = one;
            two.imm += i.sz;
            if (i.op == LOp.ldp)
            {
                two.d = i.c;
                if (pr(i.d) == pr(i.a))
                {
                    emitOne(cdb, two);
                    emitOne(cdb, one);
                    break;
                }
            }
            else
                two.a = i.c;
            emitOne(cdb, one);
            emitOne(cdb, two);
            break;
        }

        case LOp.lea:
        {
            const d = G(i.d);
            code cs;
            eaSym(cs, i.sym, i.imm);
            cs.Iop = LEA;
            setReg(cs, d);
            cs.Irex |= REX_W;
            cdb.gen(&cs);
            defG(d);
            break;
        }

        case LOp.br, LOp.bcond:
        {
            const c = i.op == LOp.br ? XC(XK.always) : xcond(i.cond);
            if (i.flags & F.toLabel)
                jcc(cdb, c.kind, c.cc, FL.code, labelCode[i.target]);
            else
                jcc(cdb, c.kind, c.cc, FL.block, blocks[i.target]);
            break;
        }

        case LOp.cbz:
        {
            // to target if a is zero (eq) or not, or with imm its bit imm - 1 is
            const a = G(i.a);
            CC cc = i.cond == COND.eq ? CC.e : CC.ne;
            if (!i.imm)
                rr(cdb, 0x85, a, a, i.sz == 8);                     // TEST a,a
            else if (i.imm - 1 < 31)
                ri(cdb, 0xF7, 0, a, 1L << (i.imm - 1), false);      // TEST a,1 << bit
            else
            {
                cdb.genc2(0x0FBA, modregrmx(3, 4, a), i.imm - 1);   // BT a,bit
                code_orrex(cdb.last(), REX_W);
                cc = i.cond == COND.eq ? CC.ae : CC.b;
            }
            if (i.flags & F.toLabel)
                jcc(cdb, XK.one, cc, FL.code, labelCode[i.target]);
            else
                jcc(cdb, XK.one, cc, FL.block, blocks[i.target]);
            break;
        }

        case LOp.brk:
            cdb.gen1(0xF4);         // HLT
            break;

        case LOp.spsub, LOp.spadd:
        {
            code cs;
            eaBase(cs, SP, i.op == LOp.spsub ? -i.imm : i.imm);
            cs.Iop = LEA;
            setReg(cs, SP);
            cs.Irex |= REX_W;
            cdb.gen(&cs);
            break;
        }

        case LOp.rev:
        {
            const d = G(i.d), a = G(i.a);
            if (i.sz == 2)
            {
                rr(cdb, MOVZXw, d, a, false);
                ri(cdb, 0xC1, 0, d, 8, false);
                cdb.last().Iflags |= CF.opsize;                     // ROL d16,8
            }
            else
            {
                movGG(cdb, d, a, w);
                cdb.gen1(0x0FC8 + (d & 7));                         // BSWAP d
                if (d & 8)
                    code_orrex(cdb.last(), REX_B);
                if (w)
                    code_orrex(cdb.last(), REX_W);
            }
            defG(d);
            break;
        }

        case LOp.call:
        {
            cgstate.calledafunc = 1;
            if (Symbol* s = i.sym)
            {
                FL fl = FL.func;
                if (!tyfunc(s.ty()))
                    fl = s.Sfl;
                cdb.gencs(CALL, 0, fl, s);
            }
            else
                cdb.gen2(0xFF, modregrmx(3, 2, G(i.a)));            // CALL a
            // the caller saved registers, in the backend's numbering
            foreach (p; 0 .. 48)
                if (x86CallClobberMask & (1UL << p))
                    used |= mask(breg(p));
            break;
        }

        case LOp.vq, LOp.vqg, LOp.vgq:
            emitVec(cdb, i);
            break;

        case LOp.vbsl:
        {
            // d = the bits of b where a has ones, else those of c
            const d = X(i.d), a = X(i.a), b = X(i.b), c = X(i.c);
            movXX(cdb, XSCR, a);
            xx(cdb, 0x660FDB, XSCR, b);             // PAND
            movXX(cdb, XSCR2, a);
            xx(cdb, 0x660FDF, XSCR2, c);            // PANDN
            xx(cdb, 0x660FEB, XSCR, XSCR2);         // POR
            movXX(cdb, d, XSCR);
            break;
        }

        case LOp.vld, LOp.vst:
        {
            // the sz (4, 8 or 16) bytes at [base + imm], or [base + index]
            const isLoad = i.op == LOp.vld;
            code cs;
            LIns m = i;
            m.flags = 0;
            m.cond = 0;
            m.sym = null;
            eaOf(cdb, cs, m, isLoad ? i.a : i.b, isLoad ? i.b : i.c);
            const t = isLoad ? X(i.d) : X(i.a);
            cs.Iop = i.sz == 16 ? (isLoad ? 0x0F10 : 0x0F11) :          // MOVUPS
                     i.sz == 8 ? (isLoad ? 0xF20F10 : 0xF20F11) :       // MOVSD
                                 (isLoad ? 0xF30F10 : 0xF30F11);        // MOVSS
            setReg(cs, t);
            cdb.gen(&cs);
            if (isLoad)
                defX(t);
            break;
        }

        default:
            printf("lirx86: %s\n", lopName(i.op));
            assert(0);
    }
}

/******************************* SSE2 ******************************/

private enum ubyte XSCR2 = 14;          // XMM14, the second vector register of the instructions here

/// 66 0F op of the packed integer instructions
private opcode_t p66(ubyte op) { return 0x660F00 | op; }

/// op d,s (reg d, rm s)
private void px(ref CodeBuilder cdb, ubyte op, uint d, uint s) { xx(cdb, p66(op), d, s); }

/// PSHUFD/PSHUFLW/PSHUFHW d,s,imm
@trusted
private void pshuf(ref CodeBuilder cdb, opcode_t op, uint d, uint s, uint imm)
{
    cdb.genc2(op, modregxrmx(3, d, s), imm);
    defX(d);
}

/// The shift by imm of 66 0F op /ext ib
@trusted
private void pshiftImm(ref CodeBuilder cdb, ubyte op, uint ext, uint d, uint imm)
{
    cdb.genc2(p66(op), modregrmx(3, ext, d), imm);
}

/// all ones
private void ones(ref CodeBuilder cdb, uint d) { px(cdb, 0x76, d, d); }      // PCMPEQD d,d
/// all zeros
private void zeros(ref CodeBuilder cdb, uint d) { px(cdb, 0xEF, d, d); }     // PXOR d,d

/// d = a op b, of op d,s; comm if a and b can be the other way around
private void two(ref CodeBuilder cdb, opcode_t op, uint d, uint a, uint b, bool comm)
{
    if (d == a)
        xx(cdb, op, d, b);
    else if (d == b && comm)
        xx(cdb, op, d, a);
    else if (d == b)
    {
        movXX(cdb, XSCR, b);
        movXX(cdb, d, a);
        xx(cdb, op, d, XSCR);
    }
    else
    {
        movXX(cdb, d, a);
        xx(cdb, op, d, b);
    }
    defX(d);
}

/* The SSE2 code of vector instruction i, of an operation sse2Has() accepts
 */
@trusted
private void emitVec(ref CodeBuilder cdb, ref LIns i)
{
    const uint v = cast(uint)i.imm;
    const lg = vlg(v);
    const n = vimm(v);
    const op = vopOf(v);
    assert(sse2Has(v));
    if (i.op == LOp.vgq)
    {
        const d = G(i.d), a = X(i.a);
        if (op == VOp.laneGp && n)
        {
            pshuf(cdb, PSHUFD, XSCR, a, lg == 3 ? 0xEE : n);
            xx(cdb, STOD, XSCR, d, lg == 3);
        }
        else
            xx(cdb, STOD, a, d, lg == 3);                   // MOVD/MOVQ d,a
        defG(d);
        return;
    }
    const d = X(i.d);
    if (i.op == LOp.vqg)
    {
        const a = G(i.a);
        xx(cdb, LODD, d, a, lg == 3);                       // MOVD/MOVQ d,a: the rest zero
        if (op == VOp.dupGp)
        {
            if (lg == 3)
                px(cdb, 0x6C, d, d);                        // PUNPCKLQDQ
            else
            {
                if (lg == 0)
                    px(cdb, 0x60, d, d);                    // PUNPCKLBW
                if (lg <= 1)
                    pshuf(cdb, PSHUFLW, d, d, 0);
                pshuf(cdb, PSHUFD, d, d, 0);
            }
        }
        else
            assert(op == VOp.insGp0);
        defX(d);
        return;
    }
    const a = i.a ? X(i.a) : 0, b = i.b ? X(i.b) : 0;
    enum S1 = XSCR, S2 = XSCR2;
    static immutable ubyte[4] padd = [0xFC, 0xFD, 0xFE, 0xD4], psub = [0xF8, 0xF9, 0xFA, 0xFB];
    static immutable ubyte[4] pcmpeq = [0x74, 0x75, 0x76, 0], pcmpgt = [0x64, 0x65, 0x66, 0];
    static immutable ubyte[2] psubus = [0xD8, 0xD9];
    static immutable ubyte[4] unpackLo = [0x60, 0x61, 0x62, 0x6C], unpackHi = [0x68, 0x69, 0x6A, 0x6D];
    static immutable ubyte[4] shiftOp = [0, 0x71, 0x72, 0x73];
    const fpfx = lg == 3 ? 0x660F00 : 0x0F00;           // packed double or single
    void result(uint s) { movXX(cdb, d, s); }
    // S1 = a > b, signed, of lanes of lg <= 2
    void gt(uint x, uint y) { movXX(cdb, S1, x); px(cdb, pcmpgt[lg], S1, y); }
    // S1 = x >u y, of lanes of lg <= 2
    void gtu(uint x, uint y)
    {
        if (lg <= 1)
        {
            // not (x -sat y == 0)
            movXX(cdb, S1, x);
            px(cdb, psubus[lg], S1, y);
            zeros(cdb, S2);
            px(cdb, pcmpeq[lg], S1, S2);
            ones(cdb, S2);
            px(cdb, 0xEF, S1, S2);
        }
        else
        {
            // with the sign bits flipped, signed
            ones(cdb, S1);
            pshiftImm(cdb, 0x72, 6, S1, 31);                // PSLLD S1,31
            movXX(cdb, S2, x);
            px(cdb, 0xEF, S2, S1);
            px(cdb, 0xEF, S1, y);
            px(cdb, 0x66, S2, S1);                          // PCMPGTD
            movXX(cdb, S1, S2);
        }
    }
    void invertS1() { ones(cdb, S2); px(cdb, 0xEF, S1, S2); }
    // S1 = max (or min) of x and y by the mask of x > y in S1
    void blend(uint x, uint y, bool max)
    {
        // S1 is the mask where x > y: max takes x there, min y
        movXX(cdb, S2, max ? x : y);
        px(cdb, 0xDB, S2, S1);                              // PAND S2,S1
        px(cdb, 0xDF, S1, max ? y : x);                     // PANDN S1,other
        px(cdb, 0xEB, S1, S2);                              // POR
    }

    final switch (op)
    {
        case VOp.add:  two(cdb, p66(padd[lg]), d, a, b, true); break;
        case VOp.sub:  two(cdb, p66(psub[lg]), d, a, b, false); break;
        case VOp.and_: two(cdb, p66(0xDB), d, a, b, true); break;
        case VOp.orr:  two(cdb, p66(0xEB), d, a, b, true); break;
        case VOp.eor:  two(cdb, p66(0xEF), d, a, b, true); break;
        case VOp.not:
            ones(cdb, S1);
            px(cdb, 0xEF, S1, a);
            result(S1);
            break;
        case VOp.neg:
            zeros(cdb, S1);
            px(cdb, psub[lg], S1, a);
            result(S1);
            break;
        case VOp.mul:
            if (lg == 1)
            {
                two(cdb, p66(0xD5), d, a, b, true);         // PMULLW
                break;
            }
            // of the odd lanes and of the even ones, by PMULUDQ, joined
            pshuf(cdb, PSHUFD, S2, a, 0xF5);
            pshuf(cdb, PSHUFD, S1, b, 0xF5);
            px(cdb, 0xF4, S2, S1);                          // PMULUDQ: lanes 1 and 3
            movXX(cdb, S1, a);
            px(cdb, 0xF4, S1, b);                           // lanes 0 and 2
            pshuf(cdb, PSHUFD, S1, S1, 0x08);
            pshuf(cdb, PSHUFD, S2, S2, 0x08);
            px(cdb, 0x62, S1, S2);                          // PUNPCKLDQ
            result(S1);
            break;
        case VOp.smax, VOp.smin:
            if (lg == 1)
            {
                two(cdb, p66(op == VOp.smax ? 0xEE : 0xEA), d, a, b, true);     // PMAXSW/PMINSW
                break;
            }
            gt(a, b);
            blend(a, b, op == VOp.smax);
            result(S1);
            break;
        case VOp.umax, VOp.umin:
            if (lg == 0)
            {
                two(cdb, p66(op == VOp.umax ? 0xDE : 0xDA), d, a, b, true);     // PMAXUB/PMINUB
                break;
            }
            // a -sat b, then + b for the maximum, or a less it for the minimum
            movXX(cdb, S1, a);
            px(cdb, psubus[lg], S1, b);
            if (op == VOp.umax)
            {
                px(cdb, padd[lg], S1, b);
                result(S1);
            }
            else
            {
                movXX(cdb, S2, a);
                px(cdb, psub[lg], S2, S1);
                result(S2);
            }
            break;
        case VOp.cmeq:
            if (lg == 3)
            {
                movXX(cdb, S1, a);
                px(cdb, 0x76, S1, b);
                pshuf(cdb, PSHUFD, S2, S1, 0xB1);
                px(cdb, 0xDB, S1, S2);
                result(S1);
            }
            else
                two(cdb, p66(pcmpeq[lg]), d, a, b, true);
            break;
        case VOp.cmgt:
            gt(a, b);
            result(S1);
            break;
        case VOp.cmge:
            gt(b, a);
            invertS1();
            result(S1);
            break;
        case VOp.cmhi:
            gtu(a, b);
            result(S1);
            break;
        case VOp.cmhs:
            gtu(b, a);
            invertS1();
            result(S1);
            break;
        case VOp.cmtst:
            movXX(cdb, S1, a);
            px(cdb, 0xDB, S1, b);
            zeros(cdb, S2);
            px(cdb, lg == 3 ? 0x76 : pcmpeq[lg], S1, S2);
            if (lg == 3)
            {
                pshuf(cdb, PSHUFD, S2, S1, 0xB1);
                px(cdb, 0xDB, S1, S2);
            }
            invertS1();
            result(S1);
            break;
        case VOp.shl, VOp.ushr, VOp.sshr:
            movXX(cdb, d, a);
            pshiftImm(cdb, shiftOp[lg], op == VOp.shl ? 6 : op == VOp.ushr ? 2 : 4, d, n);
            break;
        case VOp.ushl, VOp.sshl:
            assert(0);
        case VOp.fadd: two(cdb, fpfx | 0x58, d, a, b, true); break;
        case VOp.fsub: two(cdb, fpfx | 0x5C, d, a, b, false); break;
        case VOp.fmul: two(cdb, fpfx | 0x59, d, a, b, true); break;
        case VOp.fdiv: two(cdb, fpfx | 0x5E, d, a, b, false); break;
        case VOp.fsqrt:
            xx(cdb, fpfx | 0x51, d, a);
            defX(d);
            break;
        case VOp.fneg, VOp.fabs:
            ones(cdb, S1);
            if (op == VOp.fneg)
                pshiftImm(cdb, lg == 3 ? 0x73 : 0x72, 6, S1, lg == 3 ? 63 : 31);   // the sign bits
            else
                pshiftImm(cdb, lg == 3 ? 0x73 : 0x72, 2, S1, 1);                   // all but them
            movXX(cdb, d, a);
            xx(cdb, op == VOp.fneg ? 0x0F57 : 0x0F54, d, S1);                     // XORPS/ANDPS
            break;
        case VOp.fcmeq, VOp.fcmge, VOp.fcmgt:
        {
            // CMPPS/CMPPD x,y,pred: EQ 0, LT 1, LE 2; a >= b as b <= a, a > b as b < a
            const swap = op != VOp.fcmeq;
            movXX(cdb, S1, swap ? b : a);
            cdb.genc2(fpfx | 0xC2, modregxrmx(3, S1, swap ? a : b), op == VOp.fcmeq ? 0 : op == VOp.fcmge ? 2 : 1);
            result(S1);
            break;
        }
        case VOp.scvtf:
            xx(cdb, 0x0F5B, d, a);                          // CVTDQ2PS
            defX(d);
            break;
        case VOp.fcvtzs:
            xx(cdb, 0xF30F5B, d, a);                        // CVTTPS2DQ
            defX(d);
            break;
        case VOp.ucvtf, VOp.fcvtzu, VOp.fcvtms:
            assert(0);
        case VOp.uxtl, VOp.uxtl2:
            zeros(cdb, S1);
            movXX(cdb, S2, a);
            px(cdb, (op == VOp.uxtl ? unpackLo : unpackHi)[lg - 1], S2, S1);
            result(S2);
            break;
        case VOp.sxtl, VOp.sxtl2:
        {
            const unpack = (op == VOp.sxtl ? unpackLo : unpackHi)[lg - 1];
            if (lg == 3)
            {
                // the sign of each lane, as its high half
                movXX(cdb, S1, a);
                pshiftImm(cdb, 0x72, 4, S1, 31);            // PSRAD S1,31
                movXX(cdb, S2, a);
                px(cdb, unpack, S2, S1);
                result(S2);
            }
            else
            {
                // each lane twice, shifted down by its size, signed
                movXX(cdb, S1, a);
                px(cdb, unpack, S1, S1);
                pshiftImm(cdb, lg == 1 ? 0x71 : 0x72, 4, S1, lg == 1 ? 8 : 16);
                result(S1);
            }
            break;
        }
        case VOp.xtn:
            if (lg == 2)
                pshuf(cdb, PSHUFD, S1, a, 0x08);
            else
            {
                movXX(cdb, S1, a);
                if (lg == 0)
                {
                    // the low bytes of the words, packed unsigned
                    ones(cdb, S2);
                    pshiftImm(cdb, 0x71, 2, S2, 8);         // PSRLW S2,8
                    px(cdb, 0xDB, S1, S2);
                }
                else
                {
                    // the low halves of the words, sign extended, packed signed
                    pshiftImm(cdb, 0x72, 6, S1, 16);
                    pshiftImm(cdb, 0x72, 4, S1, 16);
                }
                zeros(cdb, S2);
                px(cdb, lg == 0 ? 0x67 : 0x6B, S1, S2);     // PACKUSWB/PACKSSDW
            }
            xx(cdb, 0xF30F7E, d, S1);                       // MOVQ d,S1: the rest zero
            defX(d);
            break;
        case VOp.zero:
            zeros(cdb, d);
            defX(d);
            break;
        case VOp.dupLane:
            if (lg == 2)
                pshuf(cdb, PSHUFD, d, a, n * 0x55);
            else if (lg == 3)
                pshuf(cdb, PSHUFD, d, a, n ? 0xEE : 0x44);
            else
            {
                movXX(cdb, d, a);
                if (lg == 0)
                    px(cdb, 0x60, d, d);
                pshuf(cdb, PSHUFLW, d, d, 0);
                pshuf(cdb, PSHUFD, d, d, 0);
            }
            break;
        case VOp.dupGp, VOp.insGp0, VOp.lane0Gp, VOp.laneGp:
            assert(0);
        case VOp.zip1, VOp.zip2:
            two(cdb, p66((op == VOp.zip1 ? unpackLo : unpackHi)[lg]), d, a, b, false);
            if (vhalf(v))
                xx(cdb, 0xF30F7E, d, d);                    // MOVQ d,d: the high half zero
            break;
        case VOp.uzp1:
            if (d == b)
            {
                movXX(cdb, S1, a);
                cdb.genc2(0x0FC6, modregxrmx(3, S1, b), 0x88);     // SHUFPS
                result(S1);
            }
            else
            {
                movXX(cdb, d, a);
                cdb.genc2(0x0FC6, modregxrmx(3, d, b), 0x88);
            }
            break;
        case VOp.addv:
            movXX(cdb, S1, a);
            if (lg == 0)
            {
                zeros(cdb, S2);
                px(cdb, 0xF6, S1, S2);                      // PSADBW: the sums of each 8
                pshuf(cdb, PSHUFD, S2, S1, 0x4E);
                px(cdb, 0xD4, S1, S2);                      // PADDQ
                result(S1);
                break;
            }
            if (lg == 1)
            {
                // the sums of pairs as 32 bits
                ones(cdb, S2);
                pshiftImm(cdb, 0x71, 2, S2, 15);            // the words 1
                px(cdb, 0xF5, S1, S2);                      // PMADDWD
            }
            pshuf(cdb, PSHUFD, S2, S1, 0x4E);
            px(cdb, 0xFE, S1, S2);
            pshuf(cdb, PSHUFD, S2, S1, 0xB1);
            px(cdb, 0xFE, S1, S2);
            result(S1);
            break;
        case VOp.smaxv, VOp.sminv, VOp.umaxv, VOp.uminv:
        {
            // halves combined: 64, 32, 16 bits (and 8)
            const ubyte o = op == VOp.smaxv ? 0xEE : op == VOp.sminv ? 0xEA : op == VOp.umaxv ? 0xDE : 0xDA;
            movXX(cdb, S1, a);
            pshuf(cdb, PSHUFD, S2, S1, 0x4E);
            px(cdb, o, S1, S2);
            pshuf(cdb, PSHUFD, S2, S1, 0xB1);
            px(cdb, o, S1, S2);
            pshuf(cdb, PSHUFLW, S2, S1, 0xB1);
            px(cdb, o, S1, S2);
            if (lg == 0)
            {
                movXX(cdb, S2, S1);
                pshiftImm(cdb, 0x71, 2, S2, 8);             // PSRLW S2,8
                px(cdb, o, S1, S2);
            }
            result(S1);
            break;
        }
        case VOp.saddlv, VOp.uaddlv:
            assert(0);
        case VOp.addp:
            pshuf(cdb, PSHUFD, S1, a, 0x4E);
            px(cdb, 0xD4, S1, a);
            result(S1);
            break;
        case VOp.none:
            assert(0);
    }
    defX(d);
}

/* d = a op b, op being of the form op rm,reg, commutative if comm
 */
private void binop(ref CodeBuilder cdb, opcode_t op, uint d, uint a, uint b, bool comm, bool w)
{
    if (d == a)
        rr(cdb, op, b, d, w);
    else if (d == b && comm)
        rr(cdb, op, a, d, w);
    else if (d == b)
    {
        movGG(cdb, SCR, b);
        movGG(cdb, d, a, w);
        rr(cdb, op, SCR, d, w);
    }
    else
    {
        movGG(cdb, d, a, w);
        rr(cdb, op, b, d, w);
    }
    defG(d);
}
