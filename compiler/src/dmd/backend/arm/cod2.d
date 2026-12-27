/**
 * Code generation 2
 *
 * Includes:
 * - math operators (+ - * / %) and functions (abs, cos, sqrt)
 * - 'string' functions (strlen, memcpy, memset)
 * - pointers (address of / dereference)
 * - struct assign, constructor, destructor
 *
 * Compiler implementation of the
 * $(LINK2 https://www.dlang.org, D programming language).
 *
 * Copyright:   Copyright (C) 1984-1998 by Symantec
 *              Copyright (C) 2000-2026 by The D Language Foundation, All Rights Reserved
 * Authors:     $(LINK2 https://www.digitalmars.com, Walter Bright)
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/arm/cod2.d, backend/cod2.d)
 * Documentation:  https://dlang.org/phobos/dmd_backend_arm_cod2.html
 * Coverage:    https://codecov.io/gh/dlang/dmd/src/master/compiler/src/dmd/backend/arm/cod2.d
 */

module dmd.backend.arm.cod2;

import core.stdc.stdio;
import core.stdc.stdlib;
import core.stdc.string;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.code;
import dmd.backend.x86.code_x86;
import dmd.backend.codebuilder;
import dmd.backend.mem;
import dmd.backend.el;
import dmd.backend.global : REGSIZE, mask;
import dmd.backend.debugprint : fl_str;
import dmd.backend.oper;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;
import dmd.backend.x86.xmm;
import dmd.backend.arm.cod1 : loadFromEA, storeToEA, getlvalue, CLIB_A, callclib;
import dmd.backend.arm.cod3 : conditionCode, genaddimm, genBranch, genCompBranch, gentstreg, movregconst,
                        movregconstant, COND, loadFloatRegConst;
import dmd.backend.arm.instr;

nothrow:
@safe:

import dmd.backend.cg : segfl, stackfl;

__gshared int cdcmp_flag;

import dmd.backend.divcoeff : choose_multiplier, udiv_coefficients;

/********************************
 * Determine index registers used by Effective Address addressing mode.
 * Params:
 *      c = code with EA filled in
 * Returns:
 *      mask of index registers
 */

regm_t idxregm(const ref code cs)
{
    regm_t regm = 0;
    if (cs.base != NOREG)
        regm |= mask(cs.base);
    if (cs.index != NOREG)
        regm |= mask(cs.index);
    return regm;
}

/*****************************
 * Registers for the right operand `e2` of an operator that only reads its
 * operands, after the left operand `e1` was evaluated into `retregs1`.
 * A register variable stays in its own register, and `e2` that is the
 * same common subexpression as `e1` shares its register.
 */
@trusted
private regm_t readOnlyRegs2(elem* e1, elem* e2, regm_t posregs, regm_t retregs1)
{
    if (e2 == e1)
        return retregs1;
    regm_t retregs2 = posregs & ~retregs1;
    if (e2.Eoper == OPvar && e2.Vsym.Sfl == FL.reg && e2.Voffset == 0 &&
        tysize(e2.Ety) == tysize(e2.Vsym.Stype.Tty) && tysize(e2.Ety) <= REGSIZE &&
        (e2.Vsym.Sregm & posregs) == e2.Vsym.Sregm)
        retregs2 |= e2.Vsym.Sregm;
    return retregs2;
}

/*****************************
 * Evaluate the operands of an operator fused with a shift: `eother` into
 * `retregs1` and the shift's operand `x` into `retregs2`, both only read.
 * When the shift is the left operand, `x` is evaluated first, keeping the
 * tree's evaluation order that side effects and common subexpressions
 * depend on.
 */
@trusted
private void evalShiftOperands(ref CGstate cg, ref CodeBuilder cdb, elem* eother, elem* x, bool shiftFirst,
    out regm_t retregs1, out regm_t retregs2)
{
    if (shiftFirst)
    {
        retregs2 = cg.allregs;
        codelem(cg, cdb, x, retregs2, !el_sideeffect(eother));
        retregs1 = readOnlyRegs2(x, eother, cg.allregs, retregs2);
        scodelem(cg, cdb, eother, retregs1, retregs2, true);
    }
    else
    {
        retregs1 = cg.allregs;
        codelem(cg, cdb, eother, retregs1, !el_sideeffect(x));
        retregs2 = readOnlyRegs2(eother, x, cg.allregs, retregs1);
        scodelem(cg, cdb, x, retregs2, retregs1, true);
    }
}

/*****************************
 * Handle operators which are more or less orthogonal
 * OPadd, OPmin, OPand, OPor, OPxor
 */

@trusted
void cdorth(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdorth(e = %p, pretregs = %s)\n",e,regm_str(pretregs));
    //elem_print(e);

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    if (pretregs == 0)                   // if don't want result
    {
        codelem(cg,cdb,e1,pretregs,false); // eval left leaf
        pretregs = 0;                          // in case they got set
        codelem(cg,cdb,e2,pretregs,false);
        return;
    }

    const ty = tybasic(e.Ety);
    tym_t ty1 = tybasic(e1.Ety);
    tym_t ty2 = tybasic(e2.Ety);
    const sz = _tysize[ty];

    /* Add or subtract an integer constant that fits an immediate field:
     *  ADD/SUB Rd,Rn,#imm12{, LSL #12}
     */
    if ((e.Eoper == OPadd || e.Eoper == OPmin) &&
        e2.Eoper == OPconst && (tyintegral(ty) || typtr(ty)) && (sz == 4 || sz == 8) &&
        _tysize[ty1] == sz && !isRegisterPair(true, ty, 0))
    {
        long c = el_tolong(e2);
        if (sz == 4)
            c = cast(int)c;
        uint op = e.Eoper == OPmin;
        const PSW = pretregs & mPSW;
        if (c < 0 && c != long.min && !PSW)    // the carry would differ
        {
            c = -c;
            op ^= 1;
        }
        uint sh = 0;
        if (c >= 0x1000 && (c & 0xFFF) == 0)
        {
            c >>= 12;
            sh = 1;
        }
        if (c >= 0 && c < 0x1000)
        {
            regm_t retregs1 = cg.allregs;
            codelem(cg, cdb, e1, retregs1, true);      // only read
            const reg_t Rn = findreg(retregs1);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            cdb.gen1(INSTR.addsub_imm(sz == 8, op, PSW != 0, sh, cast(uint)c, Rn, Rd));
            freenode(e2);
            pretregs = retregs | PSW;
            fixresult(cg,cdb,e,mask(Rd),pretregs);
            return;
        }
    }

    /* AND, ORR or EOR with a constant that is a bitmask immediate:
     *  AND/ANDS/ORR/EOR Rd,Rn,#bitmask
     */
    if ((e.Eoper == OPand || e.Eoper == OPor || e.Eoper == OPxor) && e2.Eoper == OPconst &&
        (tyintegral(ty) || typtr(ty)) && sz <= 8 && _tysize[ty1] == sz &&
        !(sz < 4 && pretregs & mPSW) && !isRegisterPair(true, ty, 0))
    {
        /* A value narrower than 32 bits is in a 32 bit register whose other
         * bits do not matter, so the constant's can be either 0 or 1
         */
        static bool encode32(ulong c, uint sz, out uint N, out uint immr, out uint imms)
        {
            const ulong m = sz < 4 ? (1UL << (sz * 8)) - 1 : 0xFFFF_FFFF;
            foreach (x; [c & m, (c & m) | ~m])
            {
                ulong v = x & 0xFFFF_FFFF;
                v |= v << 32;           // the pattern repeats in 64 bits
                if (encodeNImmrImms(v, N, immr, imms) && N == 0)
                    return true;
                if (sz == 4)
                    break;
            }
            return false;
        }
        const ulong c = el_tolong(e2);
        uint N, immr, imms;
        if (sz == 8 ? encodeNImmrImms(c, N, immr, imms) : encode32(c, sz, N, immr, imms))
        {
            const PSW = pretregs & mPSW;
            const uint opc = e.Eoper == OPand ? (PSW ? 3 : 0) : e.Eoper == OPor ? 1 : 2;
            regm_t retregs1 = cg.allregs;
            codelem(cg, cdb, e1, retregs1, true);      // only read
            const reg_t Rn = findreg(retregs1);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            cdb.gen1(INSTR.log_imm(sz == 8, opc, N, immr, imms, Rn, Rd));
            freenode(e2);
            // ANDS sets the flags, after ORR and EOR fixresult() tests the result
            fixresult(cg,cdb,e,mask(Rd) | (opc == 3 ? mPSW : 0),pretregs);
            return;
        }
    }

    /* Multiply and add or subtract:
     *  MADD Rd,Rn,Rm,Ra        Ra + Rn * Rm
     *  MSUB Rd,Rn,Rm,Ra        Ra - Rn * Rm
     */
    if ((e.Eoper == OPadd || e.Eoper == OPmin) && !(pretregs & mPSW) &&
        tyintegral(ty) && (sz == 4 || sz == 8) && !isRegisterPair(true, ty, 0))
    {
        static bool isMul(elem* x, uint sz)
        {
            return x.Eoper == OPmul && !x.Ecount && tyintegral(x.Ety) && _tysize[tybasic(x.Ety)] == sz &&
                   _tysize[tybasic(x.E1.Ety)] == sz && _tysize[tybasic(x.E2.Ety)] == sz;
        }
        elem* ea = e1;          // the addend
        elem* em = e2;          // the multiply
        if (!isMul(em, sz) && e.Eoper == OPadd && isMul(e1, sz) && OTleaf(e2.Eoper) && !e2.Ecount &&
            !(e2.Ety & mTYvolatile))
        {
            // the addend is a leaf, so evaluating it first changes nothing
            ea = e2;
            em = e1;
        }
        if (isMul(em, sz) && _tysize[tybasic(ea.Ety)] == sz && !tyfloating(ea.Ety))
        {
            const bool effects = el_sideeffect(em);
            regm_t retregsa = cg.allregs;
            codelem(cg, cdb, ea, retregsa, !effects);
            regm_t retregsn = readOnlyRegs2(ea, em.E1, cg.allregs, retregsa);
            scodelem(cg, cdb, em.E1, retregsn, retregsa, !el_sideeffect(em.E2));
            regm_t retregsm = readOnlyRegs2(em.E1, em.E2, cg.allregs & ~retregsa, retregsn);
            scodelem(cg, cdb, em.E2, retregsm, retregsa | retregsn, true);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            const reg_t Ra = findreg(retregsa);
            const reg_t Rn = findreg(retregsn);
            const reg_t Rm = findreg(retregsm);
            cdb.gen1(e.Eoper == OPadd ? INSTR.madd(sz == 8, Rm, Ra, Rn, Rd)
                                      : INSTR.msub(sz == 8, Rm, Ra, Rn, Rd));
            freenode(em);
            fixresult(cg,cdb,e,mask(Rd),pretregs);
            return;
        }
    }

    /* Add or subtract an operand shifted left by up to 4, extending it first
     * if it is converted from 32 bits:
     *  ADD/SUB Rd,Rn,Rm{, extend} {#shift}
     */
    if ((e.Eoper == OPadd || e.Eoper == OPmin) && (tyintegral(ty) || typtr(ty)) && (sz == 4 || sz == 8) &&
        _tysize[ty1] == sz && !isRegisterPair(true, ty, 0))
    {
        static bool isSmallShift(elem* x, uint sz)
        {
            return x.Eoper == OPshl && !x.Ecount && x.E2.Eoper == OPconst &&
                   el_tolong(x.E2) >= 1 && el_tolong(x.E2) <= 4 &&
                   _tysize[tybasic(x.Ety)] == sz && tyintegral(x.E1.Ety) && _tysize[tybasic(x.E1.Ety)] == sz;
        }
        elem* eadd = e1;
        elem* esh = e2;
        if (!isSmallShift(esh, sz) && e.Eoper == OPadd && isSmallShift(e1, sz) && _tysize[ty2] == sz)
        {
            eadd = e2;
            esh = e1;
        }
        if (isSmallShift(esh, sz) && _tysize[tybasic(eadd.Ety)] == sz)
        {
            const uint shift = cast(uint)el_tolong(esh.E2);
            elem* x = esh.E1;
            Extend option = sz == 8 ? Extend.LSL : Extend.UXTW;
            if (sz == 8 && (x.Eoper == OPu32_64 || x.Eoper == OPs32_64) && !x.Ecount)
            {
                option = x.Eoper == OPu32_64 ? Extend.UXTW : Extend.SXTW;
                elem* xx = x.E1;
                freenode(x);
                x = xx;
            }
            const PSW = pretregs & mPSW;
            regm_t retregs1, retregs2;
            evalShiftOperands(cg, cdb, eadd, x, esh == e1, retregs1, retregs2);
            const reg_t Rn = findreg(retregs1);
            const reg_t Rm = findreg(retregs2);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            cdb.gen1(INSTR.addsub_ext(sz == 8, e.Eoper == OPmin, PSW != 0, 0, Rm, option, shift, Rn, Rd));
            freenode(esh.E2);
            freenode(esh);
            pretregs = retregs | PSW;
            fixresult(cg,cdb,e,mask(Rd),pretregs);
            return;
        }
    }

    /* Combine with an operand shifted by a constant:
     *  ADD/SUB/AND/ORR/EOR Rd,Rn,Rm,LSL/LSR/ASR #shift
     */
    if ((e.Eoper == OPadd || e.Eoper == OPmin || e.Eoper == OPand || e.Eoper == OPor || e.Eoper == OPxor) &&
        (tyintegral(ty) || typtr(ty)) && (sz == 4 || sz == 8) && _tysize[ty1] == sz && _tysize[ty2] == sz &&
        !isRegisterPair(true, ty, 0) &&
        !(pretregs & mPSW && (e.Eoper == OPor || e.Eoper == OPxor)))
    {
        static bool isShift(elem* x, uint sz)
        {
            return (x.Eoper == OPshl || x.Eoper == OPshr || x.Eoper == OPashr) && !x.Ecount &&
                   x.E2.Eoper == OPconst && el_tolong(x.E2) >= 1 && el_tolong(x.E2) < sz * 8 &&
                   _tysize[tybasic(x.Ety)] == sz && tyintegral(x.E1.Ety) && _tysize[tybasic(x.E1.Ety)] == sz;
        }
        elem* eother = e1;
        elem* esh = e2;
        if (!isShift(esh, sz) && e.Eoper != OPmin && isShift(e1, sz))
        {
            eother = e2;
            esh = e1;
        }
        if (isShift(esh, sz))
        {
            const uint imm6 = cast(uint)el_tolong(esh.E2);
            const uint shiftType = esh.Eoper == OPshl ? 0 : esh.Eoper == OPshr ? 1 : 2;   // LSL, LSR, ASR
            elem* x = esh.E1;
            const PSW = pretregs & mPSW;
            regm_t retregs1, retregs2;
            evalShiftOperands(cg, cdb, eother, x, esh == e1, retregs1, retregs2);
            const reg_t Rn = findreg(retregs1);
            const reg_t Rm = findreg(retregs2);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            const uint sf = sz == 8;
            uint ins;
            switch (e.Eoper)
            {
                case OPadd: ins = INSTR.addsub_shift(sf, 0, PSW != 0, shiftType, Rm, imm6, Rn, Rd); break;
                case OPmin: ins = INSTR.addsub_shift(sf, 1, PSW != 0, shiftType, Rm, imm6, Rn, Rd); break;
                case OPand: ins = INSTR.log_shift(sf, PSW ? 3 : 0, shiftType, 0, Rm, imm6, Rn, Rd); break;
                case OPor:  ins = INSTR.log_shift(sf, 1, shiftType, 0, Rm, imm6, Rn, Rd); break;
                case OPxor: ins = INSTR.log_shift(sf, 2, shiftType, 0, Rm, imm6, Rn, Rd); break;
                default: assert(0);
            }
            cdb.gen1(ins);
            freenode(esh.E2);
            freenode(esh);
            pretregs = retregs | PSW;
            fixresult(cg,cdb,e,mask(Rd),pretregs);
            return;
        }
    }

    regm_t posregs = tyfloating(ty1) ? INSTR.FLOATREGS : cg.allregs;

    /* The operands are only read, as the result goes to Rd, except that a
     * narrower integer left operand is widened in place. A register variable
     * as the left operand is copied if evaluating the right one could change it.
     */
    const bool widen1 = !tyfloating(ty1) && _tysize[ty1] < sz;
    regm_t retregs1 = posregs;
    codelem(cg, cdb, e1, retregs1, !widen1 && !el_sideeffect(e2));
    reg_t Rn = findreg(retregs1);

    regm_t retregs2 = isRegisterPair(true, ty, 0) ? posregs & ~retregs1
                                                  : readOnlyRegs2(e1, e2, posregs, retregs1);
    scodelem(cg, cdb, e2, retregs2, retregs1, true);
    reg_t Rm = findreg(retregs2);

    regm_t retregs = pretregs & posregs;
    if (retregs == 0)                   /* if no return regs speced     */
        retregs = posregs;              // give us some
    reg_t Rd = allocreg(cdb, retregs, ty);

    regm_t PSW = pretregs & mPSW;

    bool isPair = isRegisterPair(true, ty, 0);

    if (tyfloating(ty1))
    {
        if (isPair && !(tycomplex(ty1) && tycomplex(ty2)))
        {
            /* A complex and a real or imaginary operand: the real one only changes
             * the real part, the imaginary one only the imaginary part
             */
            assert(e.Eoper == OPadd || e.Eoper == OPmin);
            const ftype = INSTR.szToFtype(sz / 2);
            const reg_t Rdre = findreg(retregs & INSTR.LSW);
            const reg_t Rdim = findreg(retregs & INSTR.MSW);
            const bool sub = e.Eoper == OPmin;
            void arith(reg_t Rd, reg_t Rn, reg_t Rm)
            {
                cdb.gen1(sub ? INSTR.fsub_float(ftype,Rm,Rn,Rd)   // FSUB Rd,Rn,Rm
                             : INSTR.fadd_float(ftype,Rm,Rn,Rd)); // FADD Rd,Rn,Rm
            }
            if (!tycomplex(ty1) && !tycomplex(ty2))
            {
                // a real and an imaginary operand make the two parts
                const bool imag1 = tyimaginary(ty1) != 0;
                const reg_t RdL = imag1 ? Rdim : Rdre;     // part from the left operand
                const reg_t RdR = imag1 ? Rdre : Rdim;     // part from the right operand
                void right()
                {
                    cdb.gen1(sub ? INSTR.fneg_float(ftype,Rm,RdR)   // FNEG RdR,Rm
                                 : INSTR.fmov(ftype,Rm,RdR));       // FMOV RdR,Rm
                }
                if (RdR == Rn && RdL == Rm)
                {
                    // the parts swap registers, so go through a scratch register
                    regm_t scratch = INSTR.FLOATREGS & ~(retregs | retregs1 | retregs2);
                    const reg_t Vt = allocreg(cdb, scratch, TYdouble);
                    cdb.gen1(INSTR.fmov(ftype,Rn,Vt));              // FMOV Vt,Rn
                    right();
                    cdb.gen1(INSTR.fmov(ftype,Vt,RdL));             // FMOV RdL,Vt
                }
                else if (RdR == Rn)
                {
                    cdb.gen1(INSTR.fmov(ftype,Rn,RdL));             // FMOV RdL,Rn
                    right();
                }
                else
                {
                    right();
                    cdb.gen1(INSTR.fmov(ftype,Rn,RdL));             // FMOV RdL,Rn
                }
            }
            else if (tycomplex(ty1))
            {
                const reg_t Rnre = findreg(retregs1 & INSTR.LSW);
                const reg_t Rnim = findreg(retregs1 & INSTR.MSW);
                if (tyimaginary(ty2))
                {
                    arith(Rdim, Rnim, Rm);
                    cdb.gen1(INSTR.fmov(ftype,Rnre,Rdre));        // FMOV Rdre,Rnre
                }
                else
                {
                    arith(Rdre, Rnre, Rm);
                    cdb.gen1(INSTR.fmov(ftype,Rnim,Rdim));        // FMOV Rdim,Rnim
                }
            }
            else
            {
                const reg_t Rmre = findreg(retregs2 & INSTR.LSW);
                const reg_t Rmim = findreg(retregs2 & INSTR.MSW);
                if (tyimaginary(ty1))
                {
                    arith(Rdim, Rn, Rmim);
                    cdb.gen1(sub ? INSTR.fneg_float(ftype,Rmre,Rdre)  // FNEG Rdre,Rmre
                                 : INSTR.fmov(ftype,Rmre,Rdre));      // FMOV Rdre,Rmre
                }
                else
                {
                    arith(Rdre, Rn, Rmre);
                    cdb.gen1(sub ? INSTR.fneg_float(ftype,Rmim,Rdim)  // FNEG Rdim,Rmim
                                 : INSTR.fmov(ftype,Rmim,Rdim));      // FMOV Rdim,Rmim
                }
            }
            pretregs = retregs | PSW;
            fixresult(cg,cdb,e,retregs,pretregs);
            return;
        }
        if (isPair)
        {
            assert(sz != 32);           // TODO AArch64
            Rd = findreg(retregs  & INSTR.LSW);
            Rn = findreg(retregs1 & INSTR.LSW);
            Rm = findreg(retregs2 & INSTR.LSW);

            reg_t Rd0 = findreg(retregs  & INSTR.MSW);
            reg_t Rn0 = findreg(retregs1 & INSTR.MSW);
            reg_t Rm0 = findreg(retregs2 & INSTR.MSW);

            const ftype = INSTR.szToFtype(sz / 2);
            switch (e.Eoper)
            {
                // FADD/FSUB (extended register)
                // http://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#addsub_ext
                case OPadd:
                    cdb.gen1(INSTR.fadd_float(ftype,Rm0,Rn0,Rd0));  // FADD Rd0,Rn0,Rm0 LSW
                    cdb.gen1(INSTR.fadd_float(ftype,Rm,Rn,Rd));     // FADD Rd,Rn,Rm    MSW
                    break;

                case OPmin:
                    cdb.gen1(INSTR.fsub_float(ftype,Rm0,Rn0,Rd0));  // FSUB Rd0,Rn0,Rm0 LSW
                    cdb.gen1(INSTR.fsub_float(ftype,Rm,Rn,Rd));     // FSUB Rd,Rn,Rm    MSW
                    break;

                default:
                    assert(0);
            }
            pretregs = retregs | PSW;
            fixresult(cg,cdb,e,retregs,pretregs);
            return;
        }

        if (sz == 16)                   // 128 bit float
        {
            uint clib;
            switch (e.Eoper)
            {
                case OPadd: clib = CLIB_A.add; break;
                case OPmin: clib = CLIB_A.min; break;
                case OPmul: clib = CLIB_A.mul; break;
                case OPdiv: clib = CLIB_A.div; break;

                default:
                    assert(0);
            }
            callclib(cg,cdb,e,clib,pretregs,0);
        }
        else
        {
            const ftype = INSTR.szToFtype(sz);
            switch (e.Eoper)
            {
                // FADD/FSUB (extended register)
                // http://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#addsub_ext
                case OPadd:
                    cdb.gen1(INSTR.fadd_float(ftype,Rm,Rn,Rd));     // FADD Rd,Rn,Rm
                    break;

                case OPmin:
                    cdb.gen1(INSTR.fsub_float(ftype,Rm,Rn,Rd));     // FSUB Rd,Rn,Rm
                    break;

                case OPmul:
                    cdb.gen1(INSTR.fmul_float(ftype,Rm,Rn,Rd));     // FMUL Rd,Rn,Rm
                    break;

                case OPdiv:
                    cdb.gen1(INSTR.fdiv_float(ftype,Rm,Rn,Rd));     // FDIV Rd,Rn,Rm
                    break;

                default:
                    elem_print(e);
                    assert(0);
            }
        }
        pretregs = retregs | PSW;
        fixresult(cg,cdb,e,mask(Rd),pretregs);
        return;
    }

    /* Set N and Z from the 8 or 16 bits of the result in Rd: what the
     * instruction left in the bits above them doesn't count
     */
    void narrowFlags(reg_t Rd)
    {
        cdb.gen1(INSTR.addsub_shift(0, 0, 1, 0, Rd, 32 - sz * 8, 31, 31));      // CMN WZR,Rd,LSL #(32 - bits)
    }

    switch (e.Eoper)
    {
        // ADDS/SUBS (extended register)
        // http://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#addsub_ext
        case OPadd:
        case OPmin:
        {
            uint sf = sz == 8;
            uint op = e.Eoper == OPadd ? 0 : 1;
            uint S = PSW && sz >= 4;
            uint opt = 0;
            uint imm3 = 0;
            /* Only the second operand is extended, by its own type,
             * so a narrower first operand has to be dealt with
             */
            if (_tysize[ty1] < sz && !tyfloating(ty1))
            {
                if (op == 0 && _tysize[ty2] == sz)
                {
                    const r = Rn; Rn = Rm; Rm = r;      // addition is commutative
                    const t = cast(tym_t)ty1; ty1 = ty2; ty2 = t;
                }
                else
                {
                    // Widen Rn in place
                    getregs(cdb, mask(Rn));
                    const sz1 = _tysize[ty1];
                    if (tyuns(ty1))
                        cdb.gen1(INSTR.ubfm(1, 1, 0, sz1 * 8 - 1, Rn, Rn));  // UXTB/UXTH/UXTW Rn
                    else if (sz1 == 1)
                        cdb.gen1(INSTR.sxtb_sbfm(1, Rn, Rn));                 // SXTB Rn
                    else if (sz1 == 2)
                        cdb.gen1(INSTR.sxth_sbfm(1, Rn, Rn));                 // SXTH Rn
                    else
                        cdb.gen1(INSTR.sxtw_sbfm(Rn, Rn));                    // SXTW Rn
                    ty1 = ty;
                }
            }
            uint option = _tysize[ty2] < sz ? tyToExtend(ty2) : tyToExtend(ty);
            cdb.gen1(INSTR.addsub_ext(sf, op, S, opt, Rm, option, imm3, Rn, Rd));
            if (PSW && sz < 4)
                narrowFlags(Rd);
            PSW = 0;
            pretregs &= ~mPSW;
            break;
        }

        // Logical (shifted register)
        // http://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#log_shift
        case OPand:
        case OPor:
        case OPxor:
        {
            uint sf = sz == 8;
            uint opc = e.Eoper == OPand ? 0 :
                       e.Eoper == OPor  ? 1 : 2;
            const andFlags = PSW && e.Eoper == OPand;
            if (andFlags)
            {
                if (sz >= 4)
                    opc = 3;    // ANDS
                pretregs &= ~mPSW;
            }
            uint shift = 0;
            uint N = 0;
            uint imm6 = 0;
            cdb.gen1(INSTR.log_shift(sf, opc, shift, N, Rm, imm6, Rn, Rd));
            if (andFlags && sz < 4)
                narrowFlags(Rd);
            break;
        }

        default:
            assert(0);
    }

    pretregs = retregs | PSW;
    fixresult(cg,cdb,e,mask(Rd),pretregs);
}

/*************************************************
 * Convert from ty to <extend> type according to table:
 * Params:
 *      ty = basic ty
 * Output:
 *      <extend>
 */
Extend tyToExtend(tym_t ty)
{
    //debug printf("ty: %s x%x\n", tym_str(ty), ty);
    ty = tybasic(ty);
    assert(tyintegral(ty) || ty == TYnptr || ty == TYnref || ty == TYimmutPtr);
    Extend extend;
    const sz = tysize(ty);
    with (Extend) switch (sz)
    {
        case 1: extend = UXTB; break;
        case 2: extend = UXTH; break;
        case 4: extend = UXTW; break;
        case 16:               // in case TYucent for OPpair/OPrpair
        case 8: extend = LSL;  break;
        default:
            assert(0);
    }
    if (!tyuns(ty))
        extend = cast(Extend)(extend | 4);
    //debug printf("ty: %s extend: %x\n", tym_str(ty), extend);
    return extend;
}

/*****************************
 * Returns: `e` if it is complex, otherwise a complex of type `tyc` with `e` as
 * its real or imaginary part and zero for the other.
 */
@trusted
private elem* widenToComplex(elem* e, tym_t tyc)
{
    if (tycomplex(e.Ety))
        return e;
    Vconst zero;
    elem* ez = el_const(_tysize[tybasic(e.Ety)] == 4 ? TYfloat : TYdouble, zero);
    return tyimaginary(e.Ety) ? el_bin(OPpair, tyc, ez, e)
                              : el_bin(OPpair, tyc, e, ez);
}

/*****************************
 * Handle multiply, OPmul
 */

@trusted
void cdmul(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdmul(e = %p, pretregs = %s)\n",e,regm_str(pretregs));

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    if (pretregs == 0)                   // if don't want result
    {
        codelem(cg,cdb,e1,pretregs,false); // eval left leaf
        pretregs = 0;                          // in case they got set
        codelem(cg,cdb,e2,pretregs,false);
        return;
    }

    if (tycomplex(e.Ety))
    {
        e.E1 = e1 = widenToComplex(e1, e.Ety);
        e.E2 = e2 = widenToComplex(e2, e.Ety);
    }

    const ty = tybasic(e.Ety);
    const ty1 = tybasic(e1.Ety);
    const ty2 = tybasic(e2.Ety);
    const sz = _tysize[ty];

    if (tyfloating(ty1))
    {
        if (tycomplex(ty1))
        {
            regm_t retregs1 = mask(32) | mask(33);
            codelem(cg, cdb, e1, retregs1, false);
            regm_t retregs2 = mask(34) | mask(35);
            scodelem(cg, cdb, e2, retregs2, retregs1, false);
            if (ty1 == TYcfloat)
                callclib(cg,cdb,e,CLIB_A.mulsc3,pretregs,0);
            else if (ty1 == TYcdouble)
                callclib(cg,cdb,e,CLIB_A.muldc3,pretregs,0);
            else
                assert(0);
            return;
        }
        cdorth(cg, cdb, e, pretregs);
        return;
    }

    /* Multiply two 32 bit values extended to 64 bits with
     *  UMULL/SMULL Xd,Wn,Wm
     */
    if (sz == 8 && tyintegral(ty) && (e1.Eoper == OPu32_64 || e1.Eoper == OPs32_64) && !e1.Ecount)
    {
        const conv = e1.Eoper;
        bool fits(elem* x)
        {
            if (x.Eoper == conv && !x.Ecount)
                return true;
            // the constant's type is changed in place, which a common subexpression cannot have
            if (x.Eoper != OPconst || x.Ecount)
                return false;
            const c = el_tolong(x);
            return conv == OPu32_64 ? c >= 0 && c <= uint.max : c >= int.min && c <= int.max;
        }
        if (fits(e2))
        {
            elem* x1 = e1.E1;
            freenode(e1);
            elem* x2;
            if (e2.Eoper == OPconst)
            {
                x2 = e2;
                x2.Ety = conv == OPu32_64 ? TYuint : TYint;
            }
            else
            {
                x2 = e2.E1;
                freenode(e2);
            }
            regm_t retregs1 = cg.allregs;
            codelem(cg, cdb, x1, retregs1, !el_sideeffect(x2));
            regm_t retregs2 = readOnlyRegs2(x1, x2, cg.allregs, retregs1);
            scodelem(cg, cdb, x2, retregs2, retregs1, true);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = INSTR.ALLREGS & cg.allregs;
            const reg_t Rd = allocreg(cdb, retregs, ty);
            // https://www.scs.stanford.edu/~zyedidia/arm64/umaddl.html
            cdb.gen1(INSTR.dp_3src(1, 0, conv == OPu32_64 ? 5 : 1, findreg(retregs2), 0, 31,
                                   findreg(retregs1), Rd));    // UMULL/SMULL Rd,Rn,Rm
            fixresult(cg,cdb,e,retregs,pretregs);
            return;
        }
    }

    regm_t posregs = cg.allregs;

    regm_t retregs1 = posregs;

    // the operands are only read, as the result goes to Rd, unless the right one changes the left
    codelem(cg, cdb, e1, retregs1, !el_sideeffect(e2));
    regm_t retregs2 = readOnlyRegs2(e1, e2, cg.allregs, retregs1);
    scodelem(cg, cdb, e2, retregs2, retregs1, true);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced     */
                                        /* (like if wanted flags only)  */
        retregs = INSTR.ALLREGS & posregs;    // give us some
    reg_t Rd = allocreg(cdb, retregs, ty);

    reg_t Rn = findreg(retregs1);
    reg_t Rm = findreg(retregs2);

    // http://www.scs.stanford.edu/~zyedidia/arm64/mul_madd.html
    // madd Rd,Rn,Rm,Rzr
    cdb.gen1(INSTR.madd(sz == 8, Rm, 31, Rn, Rd));

    fixresult(cg,cdb,e,retregs,pretregs);
}

/*****************************
 * Handle OPdiv, OPmod and OPremquo.
 * Note that modulo isn't defined for doubles.
 */

@trusted
void cddiv(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cddiv(e = %p, pretregs = %s)\n",e,regm_str(pretregs));

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    if (pretregs == 0)                   // if don't want result
    {
        codelem(cg,cdb,e1,pretregs,false); // eval left leaf
        pretregs = 0;                          // in case they got set
        codelem(cg,cdb,e2,pretregs,false);
        return;
    }

    if (tycomplex(e.Ety))
    {
        e.E1 = e1 = widenToComplex(e1, e.Ety);
        e.E2 = e2 = widenToComplex(e2, e.Ety);
    }

    const ty = tybasic(e.Ety);
    const ty1 = tybasic(e1.Ety);
    const ty2 = tybasic(e2.Ety);
    const sz = _tysize[ty];
    const uns = tyuns(ty1) || tyuns(ty2);  // 1 if unsigned operation, 0 if not

    if (tyfloating(ty1))
    {
        if (tycomplex(ty1))
        {
            regm_t retregs1 = mask(32) | mask(33);
            codelem(cg, cdb, e1, retregs1, false);
            regm_t retregs2 = mask(34) | mask(35);
            scodelem(cg, cdb, e2, retregs2, retregs1, false);
            if (ty1 == TYcfloat)
                callclib(cg,cdb,e,CLIB_A.divsc3,pretregs,0);
            else if (ty1 == TYcdouble)
                callclib(cg,cdb,e,CLIB_A.divdc3,pretregs,0);
            else
                assert(0);
            return;
        }
        cdorth(cg, cdb, e, pretregs);
        return;
    }

    regm_t posregs = cg.allregs;

    regm_t retregs1 = posregs;

    // the operands are only read, as the results go to other registers, unless the right one changes the left
    codelem(cg, cdb, e1, retregs1, !el_sideeffect(e2));
    regm_t retregs2 = readOnlyRegs2(e1, e2, cg.allregs, retregs1);
    scodelem(cg, cdb, e2, retregs2, retregs1, true);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   // if no return regs speced (i.e. flags only)
        retregs = INSTR.ALLREGS & posregs;    // give us some

    reg_t Rdividend = findreg(retregs1);  // dividend
    reg_t Rdivisor  = findreg(retregs2);  // divisor

    reg_t Rquo;
    reg_t Rmod;
    final switch (e.Eoper)
    {
        case OPdiv:
            Rquo = allocreg(cdb, retregs, ty);
            break;
        case OPmod:
        {
            regm_t regm = cg.allregs & ~(retregs1 | retregs2);
            Rquo = allocreg(cdb, regm, ty);
            assert(Rquo != Rdividend && Rquo != Rdivisor);
            Rmod = allocreg(cdb, retregs, ty);
            break;
        }
        case OPremquo:
        {
            regm_t regm = cg.allregs & ~(retregs1 | retregs2);
            allocreg(cdb, regm, ty);
            Rquo = findreg(regm & INSTR.LSW);
            assert(Rquo != Rdividend && Rquo != Rdivisor);
            Rmod = findreg(regm & INSTR.MSW);
            assert(Rmod != Rquo);
            break;
        }
    }

    // http://www.scs.stanford.edu/~zyedidia/arm64/sdiv.html
    // http://www.scs.stanford.edu/~zyedidia/arm64/udiv.html

    bool sf = _tysize[ty1] == 8;         // OPremquo's type is the pair of results

    // DIV Rd, Rn, Rm
    uint ins = INSTR.sdiv_udiv(sf, uns, Rdivisor, Rdividend, Rquo);
    cdb.gen1(ins);
    retregs = mask(Rquo);

    if (e.Eoper == OPmod || e.Eoper == OPremquo)
    {
        uint ins2 = INSTR.msub(sf, Rdivisor, Rdividend, Rquo, Rmod);
        cdb.gen1(ins2);
        if (e.Eoper == OPmod)
            retregs = mask(Rmod);
        else
            // MSW = Modulo, LSW = Quotient
            retregs = mask(Rquo) | mask(Rmod);
    }

    fixresult(cg,cdb,e,retregs,pretregs);
}

/***************************
 * Handle OPnot and OPbool.
 * Generate:
 *      c:      [evaluate e1]
 *      cfalse: [save reg code]
 *              clr     reg
 *              jmp     cnop
 *      ctrue:  [save reg code]
 *              clr     reg
 *              inc     reg
 *      cnop:   nop
 */

@trusted
void cdnot(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdnot() pretregs = %s\n", regm_str(pretregs));
    //elem_print(e);
    reg_t reg;
    regm_t forflags;
    elem* e1 = e.E1;

    if (pretregs == mPSW && (e.Eoper == OPnot || conditionCode(e1) != COND.ne))
    {
        /* The flags of e1 say something else than what conditionCode(e) returns, COND.ne.
         * An arm of ?: gets here, logexp() looks through OPnot and OPbool itself.
         */
        regm_t retregs = cg.allregs | mPSW;
        cdnot(cg,cdb,e,retregs);
        // not a tail call: older DMD versions turn that into a loop, where pretregs is retregs
        // https://github.com/dlang/dmd/issues/22069
        pretregs = mPSW;
        return;
    }
    if (pretregs == 0 ||
        pretregs == mPSW)
    {
        codelem(cg,cdb,e1,pretregs,false);      // evaluate e1 for cc
        return;
    }

    OPER op = e.Eoper;
    uint sz = tysize(e1.Ety);

    if (tycomplex(e1.Ety))
    {

        /* Generate:
         fcmp   d31,#0.0 // https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#floatcmp
         movi   d31,#0x0 // https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#asimdimm
         fccmp  d30,d31,#0x0,eq // https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#floatccmp
         cset   w0,eq    // OPnot:eq OPbool:ne // https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#condsel
        */

        regm_t retregs1 = INSTR.FLOATREGS;
        codelem(cg,cdb,e.E1,retregs1,1);
        const d0 = findreg(retregs1 & INSTR.LSW);
        const d1 = findreg(retregs1 & INSTR.MSW);
        const ftype = INSTR.szToFtype(sz / 2);
        cdb.gen1(INSTR.fcmp_float(ftype,0,d1));     // FCMP d1,#0.0 https://www.scs.stanford.edu/~zyedidia/arm64/fcmp_float.html
        cdb.gen1(INSTR.movi_advsimd(0,1,0xE,0,d1)); // MOVI d1,#0x0 https://www.scs.stanford.edu/~zyedidia/arm64/movi_advsimd.html
        const cond = 0;                             // eq
        const nzcv = 0;                             // #<nzcv>
        cdb.gen1(INSTR.fccmp_float(ftype,d1,cond,d0,nzcv)); // FCCMP d0,d1,#0x0,eq https://www.scs.stanford.edu/~zyedidia/arm64/fccmp_float.html

        regm_t retregs = pretregs & cg.allregs;
        if (!retregs)
            retregs = cg.allregs;
        const Rd = allocreg(cdb, retregs, tybasic(e.Ety));
        const condx = op == OPnot ? COND.ne : COND.eq;
        sz = tysize(e.Ety);
        cdb.gen1(INSTR.cset(sz == 8,condx,Rd));     // CSET Rd,eq  https://www.scs.stanford.edu/~zyedidia/arm64/cset_csinc.html
        //uint N,immr,imms;
        //assert(encodeNImmrImms(0xFF,N,immr,imms));
        //cdb.gen1(INSTR.log_imm(0,0,0,immr,imms,Rd,Rd)); // AND Rd,Rd,#0xFF
        pretregs &= ~mPSW;                          // flags already set
        fixresult(cg,cdb,e,retregs,pretregs);
    }
    else if (tyfloating(e1.Ety))
    {
        regm_t retregs1 = INSTR.FLOATREGS;
        codelem(cg,cdb,e.E1,retregs1,1);
        const V1 = findreg(retregs1);
        const ftype = INSTR.szToFtype(sz);
        cdb.gen1(INSTR.fcmpe_float(ftype,0,V1));        // FCMPE V1,#0.0

        regm_t retregs = pretregs & cg.allregs;
        if (!retregs)
            retregs = cg.allregs;
        const Rd = allocreg(cdb, retregs, tybasic(e.Ety));
        const cond = op == OPnot ? COND.ne : COND.eq;
        sz = tysize(e.Ety);
        cdb.gen1(INSTR.cset(sz == 8,cond,Rd));          // CSET Rd,eq
        uint N,immr,imms;
        if (!encodeNImmrImms(0xFF,N,immr,imms)) assert(0);
        cdb.gen1(INSTR.log_imm(0,0,0,immr,imms,Rd,Rd)); // AND Rd,Rd,#0xFF
        pretregs &= ~mPSW;                              // flags already set
        fixresult(cg,cdb,e,retregs,pretregs);
    }
    else
    {
        const posregs = cg.allregs;
        regm_t retregs1 = posregs;
        codelem(cg,cdb,e.E1,retregs1,false);
        const R1 = findreg(retregs1);       // source register

        regm_t retregs = pretregs & cg.allregs;
        if (retregs == 0)                   // if no return regs speced
                                            // (like if wanted flags only)
            retregs = INSTR.ALLREGS & posregs;    // give us some
        const tym = tybasic(e.Ety);
        reg_t Rd = allocreg(cdb, retregs, tym); // destination register

        sz = tysize(e.Ety);
        uint sf = sz == 8;

        if (tysize(e.E1.Ety) > REGSIZE)
        {
            // a register pair is zero only when both halves are
            enum reg_t R17 = 17;
            const reg_t lsw = findreg(retregs1 & INSTR.LSW);
            const reg_t msw = findreg(retregs1 & INSTR.MSW);
            cdb.gen1(INSTR.orr_shifted_register(1,0,msw,0,lsw,R17));   // ORR X17,lsw,msw
            cdb.gen1(INSTR.cmp_imm(1,0,0,R17));                         // CMP X17,#0
        }
        else
            cdb.gen1(INSTR.cmp_imm(tysize(e.E1.Ety) == 8,0,0,R1));  // CMP R1,#0
        COND cond = op == OPnot ? COND.ne : COND.eq;
        cdb.gen1(INSTR.cset(sf,cond,Rd));    // CSET Rd,EQ

        uint N,immr,imms;
        if (!encodeNImmrImms(0xFF,N,immr,imms)) assert(0);
        cdb.gen1(INSTR.log_imm(0,0,0,immr,imms,Rd,Rd)); // AND Rd,Rd,#0xFF

        fixresult(cg,cdb,e,retregs,pretregs);
    }
}

/************************
 * Complement operator
 */

@trusted
void cdcom(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdcom()\n");
    //elem_print(e);
    if (pretregs == 0)
    {
        codelem(cg,cdb,e.E1,pretregs,false);
        return;
    }
    const tyml = tybasic(e.E1.Ety);
    const sz = _tysize[tyml];
    if (tyfloating(tyml))
    {
        assert(0);
    }

    regm_t retregs1 = cg.allregs;
    codelem(cg,cdb,e.E1,retregs1,false);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced     */
                                        /* (like if wanted flags only)  */
        retregs = cg.allregs;           // give us some
    reg_t Rd = allocreg(cdb, retregs, tyml);

    const Rm = findreg(retregs1);

    /* MVN Rd, Rm{, shift #amount }
     * https://www.scs.stanford.edu/~zyedidia/arm64/mvn_orn_log_shift.html
     */
    uint sf = sz == 8;
    cdb.gen1(INSTR.log_shift(sf, 1, 0, 1, Rm, 0, 31, Rd));
    //pretregs &= ~mPSW;             // flags not set

    fixresult(cg,cdb,e,retregs,pretregs);
}

/************************
 * Bswap operator
 */

@trusted
void cdbswap(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdbswap()\n");
    //elem_print(e);
    if (pretregs == 0)
    {
        codelem(cg,cdb,e.E1,pretregs,false);
        return;
    }
    const tyml = tybasic(e.E1.Ety);
    const sz = _tysize[tyml];
    if (tyfloating(tyml))
    {
        assert(0);
    }

    const posregs = cg.allregs;
    regm_t retregs1 = posregs;
    codelem(cg,cdb,e.E1,retregs1,false);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced     */
                                        /* (like if wanted flags only)  */
        retregs = INSTR.ALLREGS & posregs;    // give us some
    reg_t Rd = allocreg(cdb, retregs, tyml);

    const Rn = findreg(retregs1);

    /* REV16/REV32/REV64 Rd,Rn
     * https://www.scs.stanford.edu/~zyedidia/arm64/rev16_int.html
     * https://www.scs.stanford.edu/~zyedidia/arm64/rev32_int.html
     * https://www.scs.stanford.edu/~zyedidia/arm64/rev64_rev.html
     */
    uint sf = sz >= 4;
    uint S = 0;
    uint opcode2 = 0;
    uint opcode = sz == 2 ? 1 : sz == 4 ? 2 : 3;
    cdb.gen1(INSTR.dp_1src(sf, S, opcode2, opcode, Rn, Rd));
    fixresult(cg,cdb,e,retregs,pretregs);
}

/*************************
 * ?: operator
 */

@trusted
void cdcond(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdcond(e = %p, pretregs = %s)\n",e,regm_str(pretregs));
    /* e1 ? e21 : e22
     */
    elem* e1 = e.E1;
    elem* e2 = e.E2;
    elem* e21 = e2.E1;
    elem* e22 = e2.E2;
    regm_t psw = pretregs & mPSW;               /* save PSW bit                 */
    const op1 = e1.Eoper;
    uint sz1 = tysize(e1.Ety);
    COND jop = conditionCode(e1);

    COND jop1 = conditionCode(e21);
    COND jop2 = conditionCode(e22);

    docommas(cdb,e1);
    cg.stackclean++;

    if (!OTrel(op1) && e1 == e21 && sz1 <= REGSIZE)
    {   // Recognize (e ? e : f)

        code* cnop1 = gen1(null, INSTR.nop);
        regm_t retregs = pretregs | mPSW;
        codelem(cg,cdb,e1,retregs,false);

        cse_flush(cdb,1);                // flush CSEs to memory
        genBranch(cdb,jop,FL.code,cast(block*)cnop1);
        freenode(e21);

        const regconsave = cg.regcon;
        const stackpushsave = cg.stackpush;

        retregs |= psw;
        if (retregs & cg.allregs)  // TODO AArch64 add support for fp registers
            cg.regimmed_set(findreg(retregs),0);
        codelem(cg,cdb,e22,retregs,false);

        andregcon(regconsave);
        assert(stackpushsave == cg.stackpush);

        pretregs = retregs;
        freenode(e2);
        cdb.append(cnop1);
        cg.stackclean--;
        return;
    }

    /* Select between two values that are cheap to compute and can not fault:
     *  CMP/FCMP ...; CSEL/FCSEL Rd,Rn,Rm,cond
     */
    static bool selectable(const(elem)* x, ref int budget)
    {
        if (--budget < 0 || x.Ety & mTYvolatile)
            return false;
        switch (x.Eoper)
        {
            case OPconst:
                return true;
            case OPvar:
                return true;
            case OPadd:
            case OPmin:
            case OPmul:
            case OPand:
            case OPor:
            case OPxor:
            case OPshl:
            case OPshr:
            case OPashr:
                return !tycomplex(x.Ety) && selectable(x.E1, budget) && selectable(x.E2, budget);
            case OPneg:
            case OPcom:
            case OPu8_16:
            case OPs8_16:
            case OPu16_32:
            case OPs16_32:
            case OPu32_64:
            case OPs32_64:
            case OP64_32:
            case OP32_16:
            case OP16_8:
                return selectable(x.E1, budget);
            default:
                return false;
        }
    }
    const tym_t tyr = tybasic(e.Ety);
    const bool selfloat = tyr == TYfloat || tyr == TYdouble;
    int budget1 = 4, budget2 = 4;
    if (OTrel(op1) && !e1.Ecount && !psw &&
        !tycomplex(e1.E1.Ety) && tysize(e1.E1.Ety) <= REGSIZE && tysize(e1.E1.Ety) != 16 &&
        (selfloat || (tyintegral(tyr) || typtr(tyr)) && (_tysize[tyr] == 4 || _tysize[tyr] == 8)) &&
        (tyfloating(e21.Ety) != 0) == selfloat && (tyfloating(e22.Ety) != 0) == selfloat &&
        selectable(e21, budget1) && selectable(e22, budget2))
    {
        // the flags first, which evaluating the values does not change
        regm_t retregsf = mPSW;
        codelem(cg,cdb,e1,retregsf,false);
        const regm_t posregs = selfloat ? INSTR.FLOATREGS : cg.allregs;
        regm_t retregs1 = posregs;
        codelem(cg,cdb,e21,retregs1,true);
        regm_t retregs2 = readOnlyRegs2(e21, e22, posregs, retregs1);
        scodelem(cg,cdb,e22,retregs2,retregs1,true);
        regm_t retregs = pretregs & posregs;
        if (!retregs)
            retregs = posregs;
        const reg_t Rd = allocreg(cdb,retregs,tyr);
        const reg_t Rn = findreg(retregs1);
        const reg_t Rm = findreg(retregs2);
        if (selfloat)
            cdb.gen1(INSTR.fcsel_float(INSTR.szToFtype(_tysize[tyr]),Rm,jop,Rn,Rd));  // FCSEL Rd,Rn,Rm,jop
        else
            cdb.gen1(INSTR.csel(_tysize[tyr] == 8,Rm,jop,Rn,Rd));    // CSEL Rd,Rn,Rm,jop
        freenode(e2);
        fixresult(cg,cdb,e,retregs,pretregs);
        cg.stackclean--;
        return;
    }

    uint sz2;
    if (0 && OTrel(op1) && sz1 <= REGSIZE && tysize(e2.Ety) <= REGSIZE && // TODO AArch64
        !e1.Ecount &&
        (jop == COND.cs || jop == COND.cc) &&
        (sz2 = tysize(e2.Ety)) <= REGSIZE &&
        e21.Eoper == OPconst &&
        e22.Eoper == OPconst
       )
    {
        /* recognize (e1 ? v1 : v2) and generate
         *   EAX = 0 or -1
         *   and EAX,v1 - v2
         *   add EAX, v2
         * AArch64 can use:
         *    compare
         *    mov x1,v2
         *    mov x2,v1
         *    csel x0,x1,x0,cond
         */
        uint sz = tysize(e.Ety);
        uint rex = (I64 && sz == 8) ? REX_W : 0;
        uint grex = rex << 16;

        regm_t retregs;
        targ_size_t v1,v2;

        if (sz2 != 1 || I64)
        {
            retregs = pretregs & (ALLREGS | mBP);
            if (!retregs)
                retregs = ALLREGS;
        }
        else
        {
            retregs = pretregs & BYTEREGS;
            if (!retregs)
                retregs = BYTEREGS;
        }

        cg.cmp_flag = 1 | rex;
        v1 = cast(targ_size_t)e21.Vllong;
        v2 = cast(targ_size_t)e22.Vllong;
        if (jop == JNC)
        {   v1 = v2;
            v2 = cast(targ_size_t)e21.Vllong;
        }

        opcode_t opcode = 0x81;
        switch (sz2)
        {   case 1:     opcode--;
                        v1 = cast(byte) v1;
                        v2 = cast(byte) v2;
                        break;

            case 2:     v1 = cast(short) v1;
                        v2 = cast(short) v2;
                        break;

            case 4:     v1 = cast(int) v1;
                        v2 = cast(int) v2;
                        break;
            default:
                        break;
        }

        if (I64 && v1 != cast(targ_ullong)cast(targ_ulong)v1)
        {
            // only zero-extension from 32-bits is available for 'or'
        }
        else if (I64 && cast(targ_llong)v2 != cast(targ_llong)cast(targ_long)v2)
        {
            // only sign-extension from 32-bits is available for 'and'
        }
        else
        {
            codelem(cg,cdb,e1,retregs,false);
            const reg = findreg(retregs);

            if (v1 == 0 && v2 == ~cast(targ_size_t)0)
            {
                cdb.gen2(0xF6 + (opcode & 1),grex | modregrmx(3,2,reg));  // NOT reg
                if (I64 && sz2 == REGSIZE)
                    code_orrex(cdb.last(), REX_W);
                if (I64 && sz2 == 1 && reg >= 4)
                    code_orrex(cdb.last(), REX);
            }
            else
            {
                v1 -= v2;
                cdb.genc2(opcode,grex | modregrmx(3,4,reg),v1);   // AND reg,v1-v2
                if (I64 && sz2 == 1 && reg >= 4)
                    code_orrex(cdb.last(), REX);
                if (v2 == 1 && !I64)
                    cdb.gen1(0x40 + reg);                     // INC reg
                else if (v2 == -1L && !I64)
                    cdb.gen1(0x48 + reg);                     // DEC reg
                else
                {   cdb.genc2(opcode,grex | modregrmx(3,0,reg),v2);   // ADD reg,v2
                    if (I64 && sz2 == 1 && reg >= 4)
                        code_orrex(cdb.last(), REX);
                }
            }

            freenode(e21);
            freenode(e22);
            freenode(e2);

            fixresult(cg,cdb,e,retregs,pretregs);
            cg.stackclean--;
            return;
        }
    }

    if (0 && op1 != OPcond && op1 != OPandand && op1 != OPoror && // TODO AArch64
        op1 != OPnot && op1 != OPbool &&
        e21.Eoper == OPconst &&
        sz1 <= REGSIZE &&
        pretregs & (mBP | ALLREGS) &&
        tysize(e21.Ety) <= REGSIZE && !tyfloating(e21.Ety))
    {   /* Recognize (e ? c : f) and generate:
         *  test e1
         *  reg = c;
         *  jop L1;
         *  reg = f;
         * L1:
         *  cnop1
         */

        code* cnop1 = gen1(null, INSTR.nop);
        regm_t retregs = mPSW;
        jop = conditionCode(e1);            // get jmp condition
        codelem(cg,cdb,e1,retregs,false);

        // Set the register with e21 without affecting the flags
        retregs = pretregs & (ALLREGS | mBP);
        if (retregs & ~cg.regcon.mvar)
            retregs &= ~cg.regcon.mvar;    // don't disturb register variables
        // NOTE: see my email (sign extension bug? possible fix, some questions
        const reg = regwithvalue(cdb,retregs,cast(targ_size_t)e21.Vllong,
                                 tysize(e21.Ety) == 8 ? 64|8 : 8);
        retregs = mask(reg);

        cse_flush(cdb,1);                // flush CSE's to memory
        genBranch(cdb,jop,FL.code,cast(block*)cnop1);
        freenode(e21);

        const regconsave = cg.regcon;
        const stackpushsave = cg.stackpush;

        codelem(cg,cdb,e22,retregs,false);

        andregcon(regconsave);
        assert(stackpushsave == cg.stackpush);

        freenode(e2);
        cdb.append(cnop1);
        fixresult(cg,cdb,e,retregs,pretregs);
        cg.stackclean--;
        return;
    }

    code* cnop1 = gen1(null, INSTR.nop);
    code* cnop2 = gen1(null, INSTR.nop);         // dummy target addresses
    logexp(cg,cdb,e1,false,FL.code,cnop1);  // evaluate condition
    const regconold = cg.regcon;
    const stackpushold = cg.stackpush;
    regm_t retregs = pretregs;
    CodeBuilder cdb1;
    cdb1.ctor();
    if (psw && jop1 != COND.ne)
    {
        retregs &= ~mPSW;
        if (!retregs)
            retregs = INSTR.ALLREGS;
        codelem(cg,cdb1,e21,retregs,false);
        fixresult(cg,cdb1,e21,retregs,pretregs);
    }
    else
        codelem(cg,cdb1,e21,retregs,false);

    cdb.append(cdb1);

    const regconsave = cg.regcon;
    cg.regcon = cast()regconold;

    const stackpushsave = cg.stackpush;
    cg.stackpush = stackpushold;

    retregs |= psw;                     // PSW bit may have been trashed
    pretregs |= psw;
    CodeBuilder cdb2;
    cdb2.ctor();
    if (psw && jop2 != COND.ne)
    {
        retregs &= ~mPSW;
        if (!retregs)
            retregs = INSTR.ALLREGS;
        codelem(cg,cdb2,e22,retregs,false);
        fixresult(cg,cdb2,e22,retregs,pretregs);
    }
    else
        codelem(cg,cdb2,e22,retregs,false);   // use same regs as E1
    pretregs = retregs | psw;
    andregcon(regconold);
    andregcon(regconsave);
    assert(cg.stackpush == stackpushsave);
    freenode(e2);
    genBranch(cdb,COND.al,FL.code,cast(block*) cnop2);
    cdb.append(cnop1);
    cdb.append(cdb2);
    cdb.append(cnop2);

    cg.stackclean--;
}

// cdcomma (same for x86_64 and AArch64)

/*********************************
 * Do && and || operators.
 * Generate:
 *              (evaluate e1 and e2, if true goto cnop1)
 *      cnop3:  NOP
 *      cg:     [save reg code]         ;if we must preserve reg
 *              CLR     reg             ;false result (set Z also)
 *              JMP     cnop2
 *
 *      cnop1:  NOP                     ;if e1 evaluates to true
 *              [save reg code]         ;preserve reg
 *
 *              MOV     reg,1           ;true result
 *                  or
 *              CLR     reg             ;if return result in flags
 *              INC     reg
 *
 *      cnop2:  NOP                     ;mark end of code
 */

@trusted
void cdloglog(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    /* We can trip the assert with the following:
     *    if ( (b<=a) ? (c<b || a<=c) : c>=a )
     * We'll generate ugly code for it, but it's too obscure a case
     * to expend much effort on it.
     * assert(pretregs != mPSW);
     */

    //printf("cdloglog() pretregs: %s\n", regm_str(pretregs));
    cg.stackclean++;
    code* cnop1 = gen1(null, INSTR.nop);
    CodeBuilder cdb1;
    cdb1.ctor();
    cdb1.append(cnop1);
    code* cnop3 = gen1(null, INSTR.nop);
    elem* e2 = e.E2;
    (e.Eoper == OPoror)
        ? logexp(cg,cdb,e.E1,1,FL.code,cnop1)
        : logexp(cg,cdb,e.E1,0,FL.code,cnop3);
    con_t regconsave = cg.regcon;
    uint stackpushsave = cg.stackpush;
    if (pretregs == 0)                 // if don't want result
    {
        int noreturn = !el_returns(e2);
        codelem(cg,cdb,e2,pretregs,false);
        if (noreturn)
        {
            regconsave.used |= cg.regcon.used;
            cg.regcon = regconsave;
        }
        else
            andregcon(regconsave);
        assert(cg.stackpush == stackpushsave);
        cdb.append(cnop3);
        cdb.append(cdb1);        // eval code, throw away result
        cg.stackclean--;
        return;
    }

    if (tybasic(e2.Ety) == TYnoreturn)
    {
        regm_t retregs2 = 0;
        codelem(cg,cdb, e2, retregs2, false);
        regconsave.used |= cg.regcon.used;
        cg.regcon = regconsave;
        assert(cg.stackpush == stackpushsave);

        regm_t retregs = pretregs & cg.allregs;
        if (!retregs)
            retregs = cg.allregs;                                     // if mPSW only

        const reg = allocreg(cdb1,retregs,TYint);                     // allocate reg for result
        movregconst(cdb1,reg,e.Eoper == OPoror,pretregs & mPSW);
        cg.regcon.immed.mval &= ~mask(reg);                      // mark reg as unavail
        pretregs = retregs;

        cdb.append(cnop3);
        cdb.append(cdb1);        // eval code, throw away result
        cg.stackclean--;
        return;
    }

    code* cnop2 = gen1(null, INSTR.nop);
    uint sz = tysize(e.Ety);
    if (tybasic(e2.Ety) == TYbool &&
      sz == tysize(e2.Ety) &&
      !(pretregs & mPSW) &&
      e2.Eoper == OPcall)
    {
        codelem(cg,cdb,e2,pretregs,false);

        andregcon(regconsave);

        // stack depth should not change when evaluating E2
        assert(cg.stackpush == stackpushsave);

        assert(sz <= 4);                                       // result better be int
        regm_t retregs = pretregs & cg.allregs;
        const reg = allocreg(cdb1,retregs,TYint);              // allocate reg for result
        movregconst(cdb1,reg,e.Eoper == OPoror,0);             // reg = 1
        cg.regcon.immed.mval &= ~mask(reg);               // mark reg as unavail
        pretregs = retregs;
        if (e.Eoper == OPoror)
        {
            cdb.append(cnop3);
            genBranch(cdb,COND.al,FL.code,cast(block*) cnop2); // JMP cnop2
            cdb.append(cdb1);
            cdb.append(cnop2);
        }
        else
        {
            genBranch(cdb,COND.al,FL.code,cast(block*) cnop2); // JMP cnop2
            cdb.append(cnop3);
            cdb.append(cdb1);
            cdb.append(cnop2);
        }
        cg.stackclean--;
        return;
    }

    logexp(cg,cdb,e2,1,FL.code,cnop1);
    andregcon(regconsave);

    // stack depth should not change when evaluating E2
    assert(cg.stackpush == stackpushsave);

    assert(sz <= 4);                                         // result better be int
    regm_t retregs = pretregs & cg.allregs;
    if (!retregs)
        retregs = cg.allregs;                                // if mPSW only
    CodeBuilder cdbcg;
    cdbcg.ctor();
    const reg = allocreg(cdbcg,retregs,TYint);               // allocate reg for result
    code* cd = cdbcg.finish();
    for (code* c1 = cd; c1; c1 = code_next(c1))              // for each instruction
        cdb1.gen(c1);                                        // duplicate it
    CodeBuilder cdbcg2;
    cdbcg2.ctor();
    movregconst(cdbcg2,reg,0,pretregs & mPSW);               // MOV reg,0
    cg.regcon.immed.mval &= ~mask(reg);                 // mark reg as unavail
    genBranch(cdbcg2,COND.al,FL.code,cast(block*) cnop2);    // JMP cnop2
    movregconst(cdb1,reg,1,pretregs & mPSW);                 // reg = 1
    cg.regcon.immed.mval &= ~mask(reg);                 // mark reg as unavail
    pretregs = retregs;
    cdb.append(cnop3);
    cdb.append(cd);
    cdb.append(cdbcg2);
    cdb.append(cdb1);
    cdb.append(cnop2);
    cg.stackclean--;
}


/*********************
 * Generate code for shift left or shift right (OPshl,OPshr,OPashr,OProl,OPror).
 */

@trusted
void cdshift(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdshift()\n");

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    if (pretregs == 0)                   // if don't want result
    {
        codelem(cg,cdb,e1,pretregs,false); // eval left leaf
        pretregs = 0;                  // in case they got set
        codelem(cg,cdb,e.E2,pretregs,false);
        return;
    }

    tym_t tyml = tybasic(e1.Ety);
    int sz = _tysize[tyml];
    assert(!tyfloating(tyml));

    regm_t posregs = cg.allregs;

    /* Shift by a constant amount:
     *  LSL/LSR/ASR Rd,Rn,#shift as UBFM/SBFM, ROR Rd,Rn,#shift as EXTR
     */
    if (e2.Eoper == OPconst && (sz == 4 || sz == 8))
    {
        const uint bits = sz * 8;
        ulong amount = el_tolong(e2);
        if (e.Eoper == OPror)
            amount &= bits - 1;         // rotating is modulo the size
        if (amount < bits)
        {
            regm_t retregs1 = posregs;
            codelem(cg, cdb, e1, retregs1, true);     // only read
            const reg_t Rn = findreg(retregs1);
            regm_t retregs = pretregs & cg.allregs;
            if (retregs == 0)
                retregs = INSTR.ALLREGS & posregs;
            const reg_t Rd = allocreg(cdb, retregs, tyml);
            const uint sf = sz == 8;
            const uint n = cast(uint)amount;
            switch (e.Eoper)
            {
                case OPshl:     cdb.gen1(INSTR.ubfm(sf, sf, (bits - n) & (bits - 1), bits - 1 - n, Rn, Rd)); break;
                case OPshr:     cdb.gen1(INSTR.ubfm(sf, sf, n, bits - 1, Rn, Rd)); break;
                case OPashr:    cdb.gen1(INSTR.sbfm(sf, sf, n, bits - 1, Rn, Rd)); break;
                case OPror:     cdb.gen1(INSTR.extract(sf, 0, sf, 0, Rn, n, Rn, Rd)); break;
                default:        assert(0);
            }
            freenode(e2);
            fixresult(cg,cdb,e,retregs,pretregs);
            return;
        }
    }

    regm_t retregs1 = posregs;
    codelem(cg, cdb, e1, retregs1, !el_sideeffect(e2)); // only read, unless e2 changes it
    regm_t retregs2 = readOnlyRegs2(e1, e2, cg.allregs, retregs1);
    scodelem(cg, cdb, e2, retregs2, retregs1, true);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced     */
                                        /* (like if wanted flags only)  */
        retregs = INSTR.ALLREGS & posregs;    // give us some
    reg_t Rd = allocreg(cdb, retregs, tyml);

    reg_t Rn = findreg(retregs1);
    reg_t Rm = findreg(retregs2);

    /* https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#dp_2src
     * https://www.scs.stanford.edu/~zyedidia/arm64/lsl_lslv.html
     * https://www.scs.stanford.edu/~zyedidia/arm64/lsr_lsrv.html
     * https://www.scs.stanford.edu/~zyedidia/arm64/asr_asrv.html
     * https://www.scs.stanford.edu/~zyedidia/arm64/ror_rorv.html
     */

    uint sf = sz == 8;
    uint S = 0;
    uint opcode;
    switch (e.Eoper)
    {
        case OPshl:     opcode = 0x8;   break;  // LSL Rd,Rn,Rm https://www.scs.stanford.edu/~zyedidia/arm64/lsl_lslv.html
        case OPshr:     opcode = 0x9;   break;
        case OPashr:    opcode = 0xA;   break;
        case OPror:     opcode = 0xB;   break;
        case OProl:     assert(0); // should have rewritten (a rol b) as (a ror -b)
        default:
            assert(0);
    }
    cdb.gen1(INSTR.dp_2src(sf, S, Rm, opcode, Rn, Rd));

    fixresult(cg,cdb,e,retregs,pretregs);
}

/***************************
 * Perform a 'star' reference (indirection).
 */

@trusted
void cdind(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdind() pregregs: %s\n", regm_str(pretregs));
    //elem_print(e);
    if (pretregs == 0)
    {
        codelem(cg,cdb,e.E1,pretregs,false);
        return;
    }
    const tym = tybasic(e.Ety);
    const sz = _tysize[tym];
    const uns  = tyuns(tym) != 0;

    const tym1 = tybasic(e.E1.Ety);
    const sz1  = _tysize[tym1];

    bool isPair = isRegisterPair(true, tym, 0);

    /* Load *(p + c) with LDR Rt,[Rp,#c] when c is a multiple of the size that
     * fits the scaled immediate, where c may be the sum of nested constants
     */
    elem* eaddr = e.E1;
    uint offset = 0;
    while (eaddr.Eoper == OPadd && !eaddr.Ecount && eaddr.E2.Eoper == OPconst &&
        !isPair && sz && sz <= 8 && tysize(eaddr.Ety) == REGSIZE)
    {
        const c = offset + el_tolong(eaddr.E2);
        if (!(c > 0 && c % sz == 0 && c / sz < 0x1000))
            break;
        offset = cast(uint)c;
        elem* p = eaddr.E1;
        freenode(eaddr.E2);
        freenode(eaddr);
        eaddr = p;
    }

    /* Load *(p + (i << log2(sz))) or *(p + i) with LDR Rt,[Rp,Ri{, LSL #log2(sz)}]
     */
    elem* eindex = null;
    uint scaled = 0;            // S field: shift the index by the size
    Extend indexExtend = Extend.LSL;
    if (!offset && eaddr.Eoper == OPadd && !eaddr.Ecount && !isPair && sz && sz <= 8 &&
        tysize(eaddr.Ety) == REGSIZE && eaddr.E2.Eoper != OPconst)
    {
        const uint log2sz = sz == 1 ? 0 : sz == 2 ? 1 : sz == 4 ? 2 : 3;
        bool isScaledIndex(elem* x)
        {
            return x.Eoper == OPshl && !x.Ecount && x.E2.Eoper == OPconst &&
                   el_tolong(x.E2) == log2sz && tysize(x.E1.Ety) == 8;
        }
        elem* a = eaddr.E1;
        elem* b = eaddr.E2;
        bool isExtended(elem* x)
        {
            return (x.Eoper == OPu32_64 || x.Eoper == OPs32_64) && !x.Ecount;
        }
        if (isScaledIndex(a) && !isScaledIndex(b) ||
            !isScaledIndex(b) && isExtended(a) && !isExtended(b))
        {
            elem* t = a; a = b; b = t;
        }
        if (isScaledIndex(b) && tysize(a.Ety) == 8)
        {
            eindex = b.E1;
            scaled = 1;
            freenode(b.E2);
            freenode(b);
        }
        else if (tysize(a.Ety) == 8 && tysize(b.Ety) == 8 && !tyfloating(b.Ety))
            eindex = b;
        if (eindex)
        {
            freenode(eaddr);
            eaddr = a;
            // a 32 bit index is extended by the addressing mode
            if ((eindex.Eoper == OPu32_64 || eindex.Eoper == OPs32_64) && !eindex.Ecount)
            {
                indexExtend = eindex.Eoper == OPu32_64 ? Extend.UXTW : Extend.SXTW;
                elem* x = eindex.E1;
                freenode(eindex);
                eindex = x;
            }
        }
    }

    // the pointer and the index are only read
    const posregs = cg.allregs;
    regm_t retregs1 = posregs;
    codelem(cg,cdb,eaddr,retregs1,true);
    const Rn = findreg(retregs1);           // Rn is the pointer
    reg_t Ri = NOREG;                       // the index register
    if (eindex)
    {
        regm_t retregsi = readOnlyRegs2(eaddr, eindex, posregs, retregs1);
        scodelem(cg,cdb,eindex,retregsi,retregs1,true);
        Ri = findreg(retregsi);
    }

    if (tyfloating(tym) || tyvector(tym))
    {
        regm_t retregs = pretregs & INSTR.FLOATREGS;
        if (retregs == 0)                   /* if no return regs speced (such as mPSW)     */
            retregs = INSTR.FLOATREGS;      // give us some

        if (isPair)
        {
            allocreg(cdb,retregs,tym);
            reg_t Rlsw = findreg(retregs & INSTR.FLOATREGS & INSTR.LSW);
            reg_t Rmsw = findreg(retregs & INSTR.FLOATREGS & INSTR.MSW);
            uint imm12 = 0;
            uint size;
            uint opc;
            INSTR.szToSizeOpcLdr(sz / 2, size, opc);
            //printf("sz: %d size: %d, opc: %d\n", sz, size, opc);
            if (Rn == Rlsw)                 // collision, reverse load order
            {
                cdb.gen1(INSTR.ldst_pos(size,1,opc,imm12+1,Rn,Rmsw)); // https://www.scs.stanford.edu/~zyedidia/arm64/ldr_imm_fpsimd.html
                cdb.gen1(INSTR.ldst_pos(size,1,opc,imm12  ,Rn,Rlsw)); // LDR Rlsw,[Rn,#imm12]
            }
            else
            {
                cdb.gen1(INSTR.ldst_pos(size,1,opc,imm12  ,Rn,Rlsw));
                cdb.gen1(INSTR.ldst_pos(size,1,opc,imm12+1,Rn,Rmsw));
            }
        }
        else if (offset || Ri != NOREG)
        {
            reg_t Rt = allocreg(cdb, retregs, tym);
            uint size, opc;
            INSTR.szToSizeOpcLdr(sz, size, opc);
            if (Ri != NOREG)
                cdb.gen1(INSTR.ldst_regoff(size,1,opc,Ri,indexExtend,scaled,Rn,Rt & 31)); // LDR Rt,[Rn,Ri{, extend #size}]
            else
                cdb.gen1(INSTR.ldst_pos(size,1,opc,offset / sz,Rn,Rt)); // LDR Rt,[Rn,#offset]
        }
        else
        {
            code cs;
            cs.base = Rn;
            cs.reg = NOREG;
            cs.index = NOREG;
            reg_t Rt = allocreg(cdb, retregs, tym);
            loadFromEA(cs, Rt, sz, sz);     // LDR Rt,[cs.base]
            cdb.gen1(cs.Iop);
        }

        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced (such as mPSW)     */
        retregs = INSTR.ALLREGS & posregs;    // give us some
    reg_t Rt = allocreg(cdb, retregs, tym);


    if (isPair)
    {
        reg_t Rlsw = findreg(retregs & INSTR.ALLREGS & INSTR.LSW);
        reg_t Rmsw = findreg(retregs & INSTR.ALLREGS & INSTR.MSW);
        uint imm12 = 0;
        if (Rn == Rlsw)                 // collision, reverse load order
        {
            cdb.gen1(INSTR.ldst_pos(3,0,1,imm12+1,Rn,Rmsw));    // LDR 64
            cdb.gen1(INSTR.ldst_pos(3,0,1,imm12  ,Rn,Rlsw));
        }
        else
        {
            cdb.gen1(INSTR.ldst_pos(3,0,1,imm12  ,Rn,Rlsw));
            cdb.gen1(INSTR.ldst_pos(3,0,1,imm12+1,Rn,Rmsw));
        }
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }

    uint decode(uint to, uint from, bool uns) { return to * 4 * 2 + from * 2 + uns; }

    // TODO AArch64 consider loadFromEA() instead
    uint opc;
    uint size;
    switch (decode(sz == 8 ? 8 : 4, sz, uns))
    {
    /*
        int  = *byte    ldrsb w0,[x1]   39C00020
        int  = *ubyte   ldrb  w0,[x1]   39400020
        int  = *short   ldrsh w0,[x1]   79C00020
        int  = *ushort  ldrh  w0,[x1]   79400020
        int  = *int     ldr   w0,[x1]   B9400020
        int  = *uint    ldr   w0,[x1]   B9400020

        long = *byte    ldrsb x0,[x1]   39800020
        long = *ubyte   ldrb  x0,[x1]   39400020
        long = *short   ldrsh x0,[x1]   79800020
        long = *ushort  ldrh  x0,[x1]   79400020
        long = *int     ldrsw x0,[x1]   B9800020
        long = *uint    ldr   x0,[x1]   B9400020
        long = *long    ldr   x0,[x1]   B9400020
     */

        case decode(4, 1, 0): size = 0; opc = 3; break; // ldrsb
        case decode(4, 1, 1): size = 0; opc = 1; break; // ldrb
        case decode(4, 2, 0): size = 1; opc = 2; break; // ldrsh
        case decode(4, 2, 1): size = 1; opc = 1; break; // ldrh
        case decode(4, 4, 0):
        case decode(4, 4, 1): size = 2; opc = 1; break; // ldr 32

        case decode(8, 1, 0): size = 0; opc = 2; break; // ldrsb
        case decode(8, 1, 1): size = 0; opc = 1; break; // ldrb
        case decode(8, 2, 0): size = 1; opc = 2; break; // ldrsh
        case decode(8, 2, 1): size = 1; opc = 1; break; // ldrh
        case decode(8, 4, 0): size = 2; opc = 2; break; // ldrsw
        case decode(8, 4, 1): size = 2; opc = 1; break; // ldr 32

        case decode(8, 8, 0):
        case decode(8, 8, 1): size = 3; opc = 1; break; // ldr 64
        default:
            printf("%d %d %d\n", sz, sz1, uns);
            assert(0);
    }

    uint VR = 0;
    if (Ri != NOREG)
        cdb.gen1(INSTR.ldst_regoff(size,VR,opc,Ri,indexExtend,scaled,Rn,Rt)); // LDR Rt,[Rn,Ri{, extend #size}]
    else
    {
        uint imm12 = offset >> size;
        cdb.gen1(INSTR.ldst_pos(size,VR,opc,imm12,Rn,Rt));
    }

    fixresult(cg,cdb,e,retregs,pretregs);
}

// void cdstrlen(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)
// void cdstrcmp(ref CGstate cg, ref CodeBuilder cdb, elem* e, ref regm_t pretregs)

/*********************************
 * Generate code for memcmp(s1,s2,n) intrinsic.
 */

@trusted
void cdmemcmp(ref CGstate cg,ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    /*  ((s1 param s2) param n)
     */

    elem* e1 = e.E1;
    assert(e1.Eoper == OPparam);

    // Get s1
    regm_t retregs1 = cg.allregs;
    codelem(cg,cdb,e1.E1,retregs1,false);
    reg_t s1 = findreg(retregs1);

    // Get s2
    regm_t retregs2 = cg.allregs & ~retregs1;
    scodelem(cg,cdb,e1.E2,retregs2,retregs1,false);
    reg_t s2 = findreg(retregs2);

    // Get Rn
    regm_t retregsn = cg.allregs & ~(retregs1 | retregs2);
    scodelem(cg,cdb,e.E2,retregsn,retregs1 | retregs2,false);
    reg_t Rn = findreg(retregsn);

    /*
        MOV  r,0
        CBZ  n,L2
        MOV  i,0
    L1: LDRB v1,[s1,i]
        LDRB v2,[s2,i]
        SUBS r,v1,v2
        B.NE L2
        ADD  i,i,1
        CMP  n,i
        B.NE L1
    L2:
    */
    /* allocate r,i,v1,v2
     */
    regm_t retregsr = cg.allregs & ~(retregs1 | retregs2 | retregsn);
    reg_t Rr = allocreg(cdb,retregsr,TYint);
    regm_t retregsi = cg.allregs & ~(retregs1 | retregs2 | retregsn | retregsr);
    reg_t Ri = allocreg(cdb,retregsi,TYint);
    regm_t retregsv1 = cg.allregs & ~(retregs1 | retregs2 | retregsn | retregsr | retregsi);
    reg_t Rv1 = allocreg(cdb,retregsv1,TYint);
    regm_t retregsv2 = cg.allregs & ~(retregs1 | retregs2 | retregsn | retregsr | retregsi | retregsv1);
    reg_t Rv2 = allocreg(cdb,retregsv2,TYint);

    getregs(cdb, retregsr | retregsi | retregsv1 | retregsv2);

    //printf("s1: %d s2: n: %d Rr: %d Ri: %d Rv1: %d Rv2: %d\n", s1,s2,Rn,Rr,Ri,Rv1,Rv2);

    movregconst(cdb,Rr,0,pretregs & mPSW);      // MOV Rr,0 setting flags in case Rn is zero

    code* cnop1 = gen1(null, INSTR.nop);        // branch target L1
    code* cnop2 = gen1(null, INSTR.nop);        // branch target L2

    code cs;

    genCompBranch(cdb,1,Rn,false,FL.code,cast(block*) cnop2);   // CBZ Rn,L2

    movregconst(cdb,Ri,0,0);                    // MOV Ri,0

    cdb.append(cnop1);                          // L1:

    cs.reg = NOREG;
    cs.base = s1;
    cs.index = Ri;
    cs.Sextend = 3; //cast(ubyte)tyToExtend(TYuchar); This encoding is not in the spec?!!
    loadFromEA(cs,Rv1,4,1);                     // LDRB Rv1,[s1,Ri]
    cdb.gen(&cs);

    cs.reg = NOREG;
    cs.base = s2;
    cs.index = Ri;
    loadFromEA(cs,Rv2,4,1);                     // LDRB Rv2,[s2,Ri]
    cdb.gen(&cs);

    cs.Iop = INSTR.subs_addsub_shift(0,Rv1,0,0,Rv2,Rr); // SUBS r,v1,v2
    cdb.gen(&cs);

    genBranch(cdb,COND.ne,FL.code,cast(block*) cnop2);  // B.NE L2

    cdb.gen1(INSTR.addsub_imm(1,0,0,0,1,Ri,Ri));        // ADD Ri,Ri,1
    cdb.gen1(INSTR.cmp_subs_addsub_shift(1,Ri,0,0,Rn)); // CMP Rn,Ri
    genBranch(cdb,COND.ne,FL.code,cast(block*) cnop1);  // B.NE L1

    cdb.append(cnop2);                                  // L2:

    pretregs &= ~mPSW;
    fixresult(cg,cdb,e,retregsr,pretregs);
}

//void cdstrcpy(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)

/*********************************
 * Generate code for memcpy(d,s,n) intrinsic.
 *  OPmemcpy
 *   /   \
 *  d  OPparam
 *       /   \
 *      s     n
 */

@trusted
void cdmemcpy(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdmemcpy()\n");
    /*  Generate the following, copying 8 bytes at a time, then 4, then 1:
        CBZ  Xn,L2
        MOV  x5,#0
        CMP  Xn,#8
        B.LO L4
      L8:
        LDR  x4,[Xs,x5]
        STR  x4,[Xd,x5]
        ADD  x5,x5,#8
        SUB  x4,Xn,x5
        CMP  x4,#8
        B.HS L8
      L4:
        SUB  x4,Xn,x5
        CMP  x4,#4
        B.LO L1T
        LDR  w4,[Xs,x5]
        STR  w4,[Xd,x5]
        ADD  x5,x5,#4
      L1T:
        CMP  Xn,x5
        B.EQ L2
      L1:
        LDRB w4,[Xs,x5]
        STRB w4,[Xd,x5]
        ADD  x5,x5,#1
        CMP  Xn,x5
        B.NE L1
      L2:
     */

    elem* e2 = e.E2;
    assert(e2.Eoper == OPparam);

    // Get s into Xs
    regm_t retregs2 = INSTR.ALLREGS & ~pretregs;
    if (!retregs2)
        retregs2 = INSTR.ALLREGS;
    tym_t ty2 = e2.E1.Ety;
    codelem(cg,cdb,e2.E1,retregs2,false);
    reg_t Xs = findreg(retregs2);

    // Need runtime check if nbytes is 0
    // (OPconst of 0 would have been removed by elmemcpy() so we should never see that)
    const zeroCheck = e2.E2.Eoper != OPconst;

    // Get nbytes into Xn
    regm_t retregs3 = INSTR.ALLREGS & ~(pretregs | retregs2);
    if (!retregs3)
        retregs3 = INSTR.ALLREGS & ~(retregs2);
    scodelem(cg,cdb,e2.E2,retregs3,retregs2,false);
    reg_t Xn = findreg(retregs3);
    freenode(e2);

    // Get d into Xd (d will be the return value)
    regm_t retregs1 = INSTR.ALLREGS & pretregs & ~(retregs2 | retregs3);
    if (!retregs1)
        retregs1 = INSTR.ALLREGS & ~(retregs2 | retregs3);
    tym_t ty1 = e.E1.Ety;
    scodelem(cg,cdb,e.E1,retregs1,retregs2 | retregs3,false);
    reg_t Xd = findreg(retregs1);

    // Allocate R4
    regm_t retregs4 = INSTR.ALLREGS & ~(retregs1 | retregs2 | retregs3);
    reg_t R4 = allocreg(cdb,retregs4,TYnptr);

    // Allocate R5
    regm_t retregs5 = INSTR.ALLREGS & ~(retregs1 | retregs2 | retregs3 | retregs4);
    reg_t R5 = allocreg(cdb,retregs5,TYnptr);

    code* cnop2 = gen1(null, INSTR.nop);
    if (zeroCheck)
        genCompBranch(cdb,1,Xn,0,FL.code,cast(block*)cnop2); // CBZ Xn,L2

    movregconst(cdb,R5,0,0);                            // MOV  x5,#0
    cg.regcon.immed.mval &= ~mask(R5);             // mark x5 as not available

    code cs;
    cs.reg = NOREG;
    cs.index = R5;
    cs.Sextend = Extend.LSL;

    code* cnop4 = gen1(null, INSTR.nop);
    code* cnop1t = gen1(null, INSTR.nop);

    cdb.gen1(INSTR.cmp_imm(1,0,8,Xn));                  // CMP  Xn,#8
    genBranch(cdb,COND.cc,FL.code,cast(block*) cnop4);  // B.LO L4
    cs.base = Xs;
    loadFromEA(cs,R4,8,8);                              // LDR  x4,[Xs,x5]
    cdb.gen(&cs);
    code* L8 = cdb.last();
    cs.base = Xd;
    storeToEA(cs,R4,8);                                 // STR  x4,[Xd,x5]
    cdb.gen(&cs);
    cdb.gen1(INSTR.addsub_imm(1,0,0,0,8,R5,R5));        // ADD  x5,x5,#8
    cdb.gen1(INSTR.addsub_shift(1,1,0,0,R5,0,Xn,R4));   // SUB  x4,Xn,x5
    cdb.gen1(INSTR.cmp_imm(1,0,8,R4));                  // CMP  x4,#8
    genBranch(cdb,COND.cs,FL.code,cast(block*) L8);     // B.HS L8

    cdb.append(cnop4);                                  // L4:
    cdb.gen1(INSTR.addsub_shift(1,1,0,0,R5,0,Xn,R4));   // SUB  x4,Xn,x5
    cdb.gen1(INSTR.cmp_imm(1,0,4,R4));                  // CMP  x4,#4
    genBranch(cdb,COND.cc,FL.code,cast(block*) cnop1t); // B.LO L1T
    cs.base = Xs;
    loadFromEA(cs,R4,4,4);                              // LDR  w4,[Xs,x5]
    cdb.gen(&cs);
    cs.base = Xd;
    storeToEA(cs,R4,4);                                 // STR  w4,[Xd,x5]
    cdb.gen(&cs);
    cdb.gen1(INSTR.addsub_imm(1,0,0,0,4,R5,R5));        // ADD  x5,x5,#4

    cdb.append(cnop1t);                                 // L1T:
    cdb.gen1(INSTR.cmp_subs_addsub_shift(1,R5,0,0,Xn)); // CMP  Xn,x5
    genBranch(cdb,COND.eq,FL.code,cast(block*) cnop2);  // B.EQ L2

    cs.base = Xs;
    loadFromEA(cs,R4,1,1);                              // LDRB w4,[Xs,x5]
    cdb.gen(&cs);
    code* L1 = cdb.last();

    cs.base = Xd;
    storeToEA(cs,R4,1);                                 // STRB w4,[Xd,x5]
    cdb.gen(&cs);

    cdb.gen1(INSTR.addsub_imm(1,0,0,0,1,R5,R5));        // ADD  x5,x5,#1

    cdb.gen1(INSTR.cmp_subs_addsub_shift(1,R5,0,0,Xn)); // CMP Xn,R5
    genBranch(cdb,COND.ne,FL.code,cast(block*) L1);     // B.NE L1

    cdb.append(cnop2);                                  // L2:

    pretregs &= ~mPSW;
    fixresult(cg,cdb,e,retregs1,pretregs);
}

/*********************************
 * Generate code for memset(s,value,numbytes) intrinsic.
 *      (s OPmemset (numbytes OPparam value))
 */

@trusted
void cdmemset(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdmemset(pretregs = %s)\n", regm_str(pretregs));
    //elem_print(e);
    elem* e2 = e.E2;
    assert(e2.Eoper == OPparam);

    elem* evalue = e2.E2;
    elem* enumbytes = e2.E1;

    const sz = tysize(evalue.Ety);
    if (sz > 1)
    {
        cdmemsetn(cg, cdb, e, pretregs);
        return;
    }

    /* generate inline code if numbytes and value are constants
     */
    if (enumbytes.Eoper == OPconst &&
        (evalue.Eoper == OPconst ||
         evalue.Eoper == OPstrpar)) // happens if evalue is a struct of 0 size
    {
        // Get nbytes into nbytesreg
        regm_t nbytesregs = 0;

        ulong value = evalue.Eoper == OPstrpar ? 0 : el_tolong(evalue) & 0xFF;
        value |= value << 8;
        value |= value << 16;
        value |= value << 32;

        regm_t valueregs;
        reg_t valuereg;
        if (value == 0)
        {
            valueregs = 0;
            valuereg = 0x1F; // xzr
        }
        else
        {
            valueregs = cg.allregs & ~(pretregs | nbytesregs);
            if (!valueregs)
                valueregs = cg.allregs & ~nbytesregs;
            valuereg = regwithvalue(cdb, valueregs, value, 64);
            valueregs = mask(valuereg);
            getregs(cdb, valueregs);
            valuereg = findreg(valueregs);
            cg.regimmed_set(valuereg, value);
        }
        freenode(evalue);

        freenode(e2);

        // Get destination into dstreg
        regm_t dstregs = cg.allregs & ~(nbytesregs | valueregs);
        scodelem(cg,cdb,e.E1,dstregs,nbytesregs | valueregs,false);
        reg_t dstreg = findreg(dstregs);
        getregs(cdb,dstregs);                      // we will be auto-incrementing dstreg

        regm_t retregs;
        if (pretregs)                              // if need return value
        {
            retregs = pretregs & ~(nbytesregs | valueregs | dstregs);
            if (!retregs)
                retregs = cg.allregs & ~(nbytesregs | valueregs | dstregs);
            reg_t retreg = allocreg(cdb,retregs,TYnptr);
            genmovreg(cdb,retreg,dstreg);           // MOV retreg,dstreg
        }

        const uint numbytes = cast(uint)el_tolong(enumbytes);
        freenode(enumbytes);
        if (const n = numbytes & ~(REGSIZE - 1))
        {
            regm_t limits = cg.allregs & ~(nbytesregs | valueregs | dstregs | retregs);
            reg_t limit = regwithvalue(cdb,limits,n / REGSIZE,64);      // MOV limit,#n / REGSIZE
            getregs(cdb,limits);                                        // we're going to overwrite `limit`
            cdb.gen1(INSTR.addsub_ext(1,0,0,0,limit,6,3,dstreg,limit)); // ADD limit,dstreg,limit,UXTW #3

            code* cnop = gen1(null, INSTR.nop);
            cdb.append(cnop);

            cdb.gen1(INSTR.ldst_immpost(3,0,0,8,dstreg,valuereg));      // STR  valuereg,[dstreg],#8        // *dstreg++ = valuereg
            cdb.gen1(INSTR.cmp_subs_addsub_shift(1,dstreg,0,0,limit));  // CMP  limit,dstreg
            genBranch(cdb,COND.ne,FL.code,cast(block*)cnop);            // JNE cnop
        }

        auto remainder = numbytes & (REGSIZE - 1);
        if (remainder >= 4)
        {
            cdb.gen1(INSTR.ldst_immpost(2,0,0,4,dstreg,valuereg));      // STR  valuereg,[dstreg],#4        // *dstreg++ = valuereg
            remainder -= 4;
        }
        for (; remainder; --remainder)
            cdb.gen1(INSTR.ldst_immpost(0,0,0,1,dstreg,valuereg));      // STRB valuereg,[dstreg],#1        // *dstreg++ = valuereg
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }

    /* call memset()
     * ptr => x0
     * value => w1
     * num => x2
     */

    // Get nbytes into x2
    regm_t nbytesregs = mask(2);
    codelem(cg,cdb,enumbytes,nbytesregs,false);

    // Get value into w1
    regm_t valueregs = mask(1);
    scodelem(cg,cdb,evalue,valueregs,nbytesregs,false);

    freenode(e2);

    // Get destination into x0
    regm_t dstregs = mask(0);
    scodelem(cg,cdb,e.E1,dstregs,nbytesregs | valueregs,false);

    callclib(cg,cdb,null,CLIB_A.memset,pretregs,0);        // memset(void* ptr, int value, size_t num)
}

/***********************************************
 * Do memset for values larger than a byte.
 * Has many similarities to cod4.cdeq().
 * Doesn't work for 16 bit code.
 */
@trusted
private void cdmemsetn(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdmemsetn(pretregs = %s)\n", regm_str(pretregs));
    elem* e2 = e.E2;
    assert(e2.Eoper == OPparam);

    /*  evalue: value to store
        szv: size in bytes of value
        tyv: type of value
        vregs: mask of registers for evalue
        Rv: register holding evalue
        Rvhi: MSW register holding evalue for 2*REGSIZE

        enelems: count of evalues to store
        cregs: mask of registers enelems is in
        Rc: register with count

        e.E1: pointer to destination
        dregs: mask of registers for pointer to destination
        Rd: pointer to destination, return value

        Rp: incrementing pointer
        Rlim: limit pointer value
     */

    // Set cregs to count of elems
    elem* enelems = e2.E1;
    regm_t cregs = cg.allregs & ~pretregs;
    if (!cregs)
        cregs = cg.allregs;
    codelem(cg,cdb,enelems,cregs,false);

    // Set vregs to value
    elem* evalue = e2.E2;
    tym_t tyv = tybasic(evalue.Ety);
    const szv = tysize(tyv);
    assert(cast(int)szv > 1);
    regm_t vregs = cg.allregs & ~cregs;
    scodelem(cg,cdb,evalue,vregs,cregs,false);

    /* Necessary because if evalue calls a function, and that function never returns,
     * it doesn't affect registers. Which means those registers can be used for enregistering
     * variables, and next pass fails because it can't use those registers, and so cannot
     * allocate registers for vregs. See ice11596.d
     */
    useregs(vregs);

    // Set [Rvhi,Rv] to value
    reg_t Rv = findreg(vregs);
    reg_t Rvhi = NOREG;
    if (szv == 2 * REGSIZE)
    {
        Rv   = findreg(vregs & INSTR.LSW);
        Rvhi = findreg(vregs & INSTR.MSW);
    }

    freenode(e2);

    // Set Rd to destination
    regm_t dregs = cg.allregs & ~(cregs | vregs);
    assert(dregs);
    scodelem(cg,cdb,e.E1,dregs,cregs | vregs,false);
    reg_t Rd = findreg(dregs);

    reg_t Rp = Rd;
    if (pretregs)                              // if need return value
    {
        regm_t mRp = pretregs & ~(dregs | cregs | vregs);
        if (!mRp)
            mRp = cg.allregs & ~(dregs | cregs | vregs);
        Rp = allocreg(cdb, mRp, TYnptr);
        getregs(cdb, mRp);
        genmovreg(cdb,Rp,Rd);            // MOV Rp,Rd
    }

    // allocate limit register Rl
    regm_t lims = cg.allregs & ~(dregs | cregs | vregs | mask(Rp));
    const Rl = allocreg(cdb, lims, TYnptr);

    getregs(cdb,mask(Rp) | lims);               // modify Rp,Rl

    /* Generate:
        cbz     Rc, L1
        add     Rl, Rd, Rc, uxtw #2
        mov     Rp, Rd
    L2: str     Rv, [Rp], #4
        cmp     Rp, Rl
        b.ne    L2
    L1: nop
     */
    reg_t Rc = findreg(cregs);
    code* c1 = gen1(null, INSTR.nop);
    uint sf = tysize(enelems.Ety) == 8;
    genCompBranch(cdb,sf,Rc,0,FL.code,cast(block*)c1);  // cbz Rc,c1

    // http://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#addsub_ext
    uint op = 0;                // add
    uint S = 0;                 // don't set flags
    uint opt = 0;
    uint option = tyToExtend(enelems.Ety);
    const uint imm3 = szv == 2 ? 1 : szv == 4 ? 2 : szv == 8 ? 3 : 4;   // log2(szv), the scale of Rc
    cdb.gen1(INSTR.addsub_ext(1,op,S,opt,Rc,option,imm3,Rd,Rl));

    if (Rp != Rd)
        genmovreg(cdb,Rp,Rd);

    /* STRH/STR Rv,[Rp],#size    // *Rp++ = Rv
     * A 16 byte element is stored as two 8 byte halves
     */
    assert(szv == 2 || szv == 4 || szv == 8 || szv == 16);
    const uint stsz = szv == 16 ? 8 : szv;
    const uint size = stsz == 2 ? 1 : stsz == 4 ? 2 : 3;
    uint strPost(reg_t Rt) { return INSTR.ldst_immpost(size,0,0,stsz,Rp,Rt); }
    cdb.gen1(strPost(Rv));                                            // L2: STR Rv,[Rp],#stsz
    code* L2 = cdb.last();
    if (szv == 16)
        cdb.gen1(strPost(Rvhi));                                      // STR Rvhi,[Rp],#8
    cdb.gen1(INSTR.cmp_subs_addsub_shift(1,Rl,0,0,Rp));           // CMP Rp,Rl
    genBranch(cdb,COND.ne,FL.code,cast(block*)L2);                // b.ne L2
    cdb.append(c1);

    fixresult(cg,cdb,e,dregs,pretregs);
}

/**********************
 * Do structure assignments.
 * This should be fixed so that (s1 = s2) is rewritten to (&s1 = &s2).
 * Mebbe call cdstreq() for double assignments???
 */

@trusted
void cdstreq(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdstreq(e = %p, pretregs = %s)\n", e, regm_str(pretregs));
    //elem_print(e);
    char need_DS = false;
    elem* e1 = e.E1;
    elem* e2 = e.E2;
    uint numbytes = cast(uint)type_size(e.ET);          // # of bytes in structure/union
    //printf("numbytes: %u\n", numbytes);

    docommas(cdb,e2);

    /* The destination is written and the source read through their addresses,
     * so both have to be allocated
     */
    if (e1.Eoper == OPvar)
        e1.Vsym.Sflags |= SFLread;
    if (e2.Eoper == OPvar)
        e2.Vsym.Sflags |= SFLread;

    if (OTcall(e2.Eoper) && tyaggregate(e2.Ety))
    {
        import dmd.backend.arm.cod1 : aarch64Aggregate, aggregateRetRegs, storeAggregateRegs, AggregateABI;
        const a = aarch64Aggregate(e2.ET);
        regm_t rregs = aggregateRetRegs(a);
        if (rregs)
        {
            // the struct is returned in registers, store them into the destination
            codelem(cg,cdb,e2,rregs,false);
            regm_t dstregs = cg.allregs & ~(rregs | cg.regcon.mvar);
            if (e1.Eoper == OPind)
                scodelem(cg,cdb,e1.E1,dstregs,rregs,false);
            else
                cdrelconst(cg,cdb,e1,dstregs);
            freenode(e1);
            storeAggregateRegs(cdb, a, findreg(dstregs), a.kind == AggregateABI.Kind.hfa ? 32 : 0);
            if (pretregs)
            {
                // the value of the assignment is the address of the destination
                fixresult(cg,cdb,e,dstregs,pretregs);
            }
            return;
        }
    }

    /* Copy a small aggregate between operands in memory through their
     * addressing modes, without computing their addresses
     */
    bool inMemory(elem* x)
    {
        return !x.Ecount && (x.Eoper == OPvar && x.Vsym.Sfl != FL.reg || x.Eoper == OPind);
    }
    if (!pretregs && numbytes && numbytes <= 32 && inMemory(e1) && inMemory(e2))
    {
        // an indexed addressing mode takes no offset, so is only good for one access
        const bool oneAccess = numbytes == 1 || numbytes == 2 || numbytes == 4 || numbytes == 8;
        code csrc;
        getlvalue(cg,cdb,csrc,e2,0,RM.load);
        const regm_t srcregs = idxregm(csrc);
        code cdst;
        getlvalue(cg,cdb,cdst,e1,srcregs,RM.store);
        assert(csrc.reg == NOREG && cdst.reg == NOREG);
        assert(oneAccess || (csrc.index == NOREG && cdst.index == NOREG));
        regm_t regm = cg.allregs & ~(cg.regcon.mvar | srcregs | idxregm(cdst));
        const reg_t Rv = allocreg(cdb, regm, TYllong);
        for (uint off = 0; off < numbytes; )
        {
            const uint left = numbytes - off;
            const uint n = left >= 8 ? 8 : left >= 4 ? 4 : left >= 2 ? 2 : 1;
            code cs = csrc;
            cs.IEV1.Voffset += off;
            loadFromEA(cs, Rv, n == 8 ? 8 : 4, n);
            cdb.gen(&cs);
            cs = cdst;
            cs.IEV1.Voffset += off;
            storeToEA(cs, Rv, n);
            cdb.gen(&cs);
            off += n;
        }
        freenode(e1);
        freenode(e2);
        return;
    }

    /* The address registers and the copy register are scratch,
     * so they must not be register variables
     */
    const regm_t scratch = cg.allregs & ~cg.regcon.mvar;

    // load pointer to rvalue into source register
    regm_t srcregs = scratch & ~pretregs;
    if (!srcregs)
        srcregs = scratch;
    if (e2.Eoper == OPind)             // if (.. = *p)
    {
        codelem(cg,cdb,e2.E1,srcregs,false);
        freenode(e2);
    }
    else if (e2.Eoper == OPvar)
    {
        cdrelconst(cg,cdb,e2,srcregs);
        freenode(e2);
    }
    else
    {
        codelem(cg,cdb,e2,srcregs,false);
    }

    // load pointer to lvalue (destination), keeping the source pointer
    regm_t dstregs = scratch & ~(pretregs | srcregs);
    if (!dstregs)
        dstregs = scratch & ~srcregs;
    if (e1.Eoper == OPind)               // if (*p = ..)
    {
        scodelem(cg,cdb,e1.E1,dstregs,srcregs,false);
    }
    else
        cdrelconst(cg,cdb,e1,dstregs);
    freenode(e1);

    regm_t regm = scratch & ~(srcregs | dstregs);
    allocreg(cdb, regm, TYint);
    reg_t Rv = findreg(regm);

    reg_t Rs = findreg(srcregs);
    reg_t Rd = findreg(dstregs);

    getregs(cdb,srcregs | dstregs | regm);
    if (numbytes <= REGSIZE * 7)
    {
        code csrc;
        csrc.base = Rs;
        csrc.index = NOREG;
        csrc.reg = NOREG;

        code cdst;
        cdst.base = Rd;
        cdst.index = NOREG;
        cdst.reg = NOREG;

        ulong offset;

        while (numbytes >= REGSIZE)
        {
            loadFromEA(csrc,Rv,8,8);
            cdb.genc1(csrc.Iop,0,FL.offset,offset);
            storeToEA(cdst,Rv,8);
            cdb.genc1(cdst.Iop,0,FL.offset,offset);
            offset += REGSIZE;
            numbytes -= REGSIZE;
        }

        while (numbytes >= 4)
        {
            loadFromEA(csrc,Rv,4,4);
            cdb.genc1(csrc.Iop,0,FL.offset,offset);
            storeToEA(cdst,Rv,4);
            cdb.genc1(cdst.Iop,0,FL.offset,offset);
            offset += 4;
            numbytes -= 4;
        }

        while (numbytes >= 2)
        {
            loadFromEA(csrc,Rv,4,2);
            cdb.genc1(csrc.Iop,0,FL.offset,offset);
            storeToEA(cdst,Rv,2);
            cdb.genc1(cdst.Iop,0,FL.offset,offset);
            offset += 2;
            numbytes -= 2;
        }

        if (numbytes)
        {
            loadFromEA(csrc,Rv,4,1);
            cdb.genc1(csrc.Iop,0,FL.offset,offset);
            storeToEA(cdst,Rv,1);
            cdb.genc1(cdst.Iop,0,FL.offset,offset);
        }
    }
    else
    {
        /*
            mov   Rc, #count*8
            mov   Ri, #0x0
        L2: ldr   Rv, [Rs, Ri]
            str   Rv, [Rd, Ri]
            add   Ri, Ri, #8
            cmp   Ri, Rc
            b.ne  L2
         */

        uint remainder = numbytes & (REGSIZE - 1);
        numbytes /= REGSIZE;            // number of words

        regm_t iregs = cg.allregs & ~(srcregs | dstregs | regm);
        reg_t Ri = allocreg(cdb,iregs,TYnptr);

        regm_t cregs = cg.allregs & ~(srcregs | dstregs | regm | iregs);
        reg_t Rc = allocreg(cdb,cregs,TYnptr);

        code csrc;
        csrc.base = Rs;
        csrc.index = Ri;
        csrc.reg = NOREG;
        csrc.Sextend = 3;                               // LSL

        code cdst;
        cdst.base = Rd;
        cdst.index = Ri;
        cdst.reg = NOREG;
        cdst.Sextend = 3;                               // LSL

        movregconst(cdb,Rc,numbytes * 8,0);             // mov   Rc,#count * 8
        movregconst(cdb,Ri,0,0);                        // mov   Ri,0

        loadFromEA(csrc,Rv,8,8);                        // L2:   ldr Rv,[Rs,Ri]
        cdb.genc1(csrc.Iop,0,FL.unde,0);
        code* L2 = cdb.last();
        storeToEA(cdst,Rv,8);                           // str  Rv,[Rd,Ri]
        cdb.genc1(cdst.Iop,0,FL.unde,0);

        cdb.gen1(INSTR.add_addsub_imm(1,0,8,Ri,Ri));    // add  Ri,Ri,#0x8 https://www.scs.stanford.edu/~zyedidia/arm64/add_addsub_imm.html
        cdb.gen1(INSTR.cmp_subs_addsub_shift(0,Rc,0,0,Ri));         // cmp  Ri,Rc
        genBranch(cdb,COND.ne,FL.code,cast(block*)L2);  // b.ne L2
        cg.regcon.immed.mval &= ~mask(Ri);              // Ri no longer holds 0

        uint offset = 0;
        if (remainder & 4)
        {
            loadFromEA(csrc,Rv,4,4);                    // ldr  Rv,[Rs,Ri]
            cdb.genc1(csrc.Iop,0,FL.unde,offset);
            storeToEA(cdst,Rv,4);                       // str  Rv,[Rd,Ri]
            cdb.genc1(cdst.Iop,0,FL.unde,offset);
            cdb.gen1(INSTR.add_addsub_imm(1,0,4,Ri,Ri)); // add  Ri,Ri,#0x4 https://www.scs.stanford.edu/~zyedidia/arm64/add_addsub_imm.html
            offset += 4;
        }
        if (remainder & 2)
        {
            loadFromEA(csrc,Rv,2,2);                    // ldrh  Rv,[Rs,Ri]
            cdb.genc1(csrc.Iop,0,FL.unde,offset);
            storeToEA(cdst,Rv,2);                       // strh  Rv,[Rd,Ri]
            cdb.genc1(cdst.Iop,0,FL.unde,offset);
            cdb.gen1(INSTR.add_addsub_imm(1,0,2,Ri,Ri)); // add  Ri,Ri,#0x2 https://www.scs.stanford.edu/~zyedidia/arm64/add_addsub_imm.html
            offset += 2;
        }
        if (remainder & 1)
        {
            loadFromEA(csrc,Rv,1,1);                    // ldrb  Rv,[Rs,Ri]
            cdb.genc1(csrc.Iop,0,FL.unde,offset);
            storeToEA(cdst,Rv,1);                       // strb  Rv,[Rd,Ri]
            cdb.genc1(cdst.Iop,0,FL.unde,offset);
        }
    }
    assert(!(pretregs & mPSW));
    if (pretregs)
    {   // ES:DI points past what we want

        //cdb.genc2(0x81,(rex << 16) | modregrm(3,5,DI), type_size(e.ET));   // SUB DI,numbytes

        const tym = tybasic(e.Ety);
        if (tym == TYucent)
        {
            /* https://issues.dlang.org/show_bug.cgi?id=22175
             * The trouble happens when the struct size does not fit exactly into
             * 2 registers. Then the type of e becomes a TYucent, not a TYstruct,
             * and we need to dereference DI to get the ucent
             */

            // dereference DI
            regm_t retregs = pretregs & ~srcregs;
            if (!retregs)
                retregs = cg.allregs & ~srcregs;
            allocreg(cdb,retregs,tym);

            reg_t msreg = findreg(retregs & INSTR.MSW);

            code cs;
            cs.base = Rs;
            cs.index = NOREG;
            cs.reg = NOREG;

            loadFromEA(cs,msreg,8,8);                   // ldr  msreg,[Rs,REGSIZE]
            cdb.genc1(cs.Iop,0,FL.offset,REGSIZE);

            reg_t lsreg = findreg(retregs & INSTR.LSW);
            loadFromEA(cs,lsreg,8,8);                   // ldr  lsreg,[Rs]
            cdb.genc1(cs.Iop,0,FL.offset,0);

            fixresult(cg,cdb,e,retregs,pretregs);
            return;
        }

        fixresult(cg,cdb,e,dstregs,pretregs);
    }
}

/**********************
 * Get the address of.
 * Is also called by cdstreq() to set up pointer to a structure.
 */

@trusted
void cdrelconst(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdrelconst(e = %p, pretregs = %s)\n", e, regm_str(pretregs));

    /* The following should not happen, but cgelem.c is a little stupid.
     * Assertion can be tripped by func("string" == 0); and similar
     * things. Need to add goals to optelem() to fix this completely.
     */
    //assert((pretregs & mPSW) == 0);
    if (pretregs & mPSW)
    {
        pretregs &= ~mPSW;
        gentstreg(cdb,31,1);            // SP is never 0
    }
    if (!pretregs)
        return;

    assert(e);
    /* A register variable has no address, so it has to be in memory when
     * its address is taken
     */
    if (e.Eoper == OPvar && e.Vsym.Sfl == FL.reg)
    {
        import dmd.backend.x86.cgreg : cgreg_unregister;
        cgreg_unregister(cg, e.Vsym.Sregm);
    }
    tym_t tym = tybasic(e.Ety);
    switch (tym)
    {
        case TYstruct:
        case TYarray:
        case TYreal:
        case TYireal:
        case TYcreal:
            tym = TYnptr;               // don't confuse allocreg()
            break;

        default:
            if (tyfunc(tym))
                tym = TYnptr;
            break;
    }
    //assert(tym & typtr);              // don't fail on (int)&a

    reg_t lreg = allocreg(cdb,pretregs,tym); // offset of the address
    getoffset(cg,cdb,e,lreg);
}

/*********************************
 * Load the offset portion of the address represented by e into
 * reg.
 */

@trusted
void getoffset(ref CGstate cg, ref CodeBuilder cdb,elem* e,reg_t reg)
{
    enum log = false;
    if (log) printf("getoffset(e = %p, reg = %s)\n", e, regm_str(mask(reg)));
    code cs;
    cs.Iflags = CF.zero;
    ubyte rex = 0;
    cs.Irex = rex;
    assert(e.Eoper == OPvar || e.Eoper == OPrelconst);
    auto fl = el_fl(e);
    //printf("fl: %s\n", fl_str(fl));
    //symbol_print(*e.Vsym);
    switch (fl)
    {
        case FL.datseg:
            cs.IEV1.Vpointer = e.Vpointer;
            goto L3;

        case FL.tlsdata:
            if (config.exe & EX_OSX64 && cg.AArch64)
            {
                if (log) printf("OSX AArch64 threaded\n");
                uint ins = INSTR.adr(1,0,reg);          // ADRP reg,0x0 RELOC_TLVP_LOAD_PAGE21
                cdb.gencs1(ins,0,fl,e.Vsym);
                ins = INSTR.ldr_imm_gen(1,reg,reg,0);   // LDR  reg,[reg] RELOC_TLVP_LOAD_PAGEOFF12
                cdb.gencs1(ins,0,fl,e.Vsym);
                cdb.last.Iflags |= CF.add;
                return;
            }
            if (config.exe & EX_posix)
            {
                if (log) printf("posix threaded\n");
                uint ins = INSTR.systemmove(1,INSTR.tpidr_el0,reg); // MRS reg,tpidr_el0
                cdb.gen1(ins);

                ins = INSTR.addsub_imm(1,0,0,1,0,reg,reg);          // ADD reg,reg,#0,lsl #12
                cdb.gencs1(ins,0,fl,e.Vsym);

                ins = INSTR.addsub_imm(1,0,0,0,0,reg,reg);          // ADD reg,reg,#0
                cdb.gencs1(ins,0,fl,e.Vsym);
                cdb.last.Iflags |= CF.add;
                return;
            }
            assert(0);
static if (0)
{
        if (config.exe & EX_posix)
        {
            if (config.flags3 & CFG3pic)
            {
                if (I64)
                {
                    /* Generate:
                     *   LEA DI,s@TLSGD[RIP]
                     */
                    //assert(reg == DI);
                    code css;
                    css.Irex = REX | REX_W;
                    css.Iop = LEA;
                    css.Irm = modregrm(0,reg,5);
                    if (reg & 8)
                        css.Irex |= REX_R;
                    css.Iflags = CFopsize;
                    css.IFL1 = fl;
                    css.IEV1.Vsym = e.Vsym;
                    css.IEV1.Voffset = e.Voffset;
                    cdb.gen(&css);
                }
                else
                {
                    /* Generate:
                     *   LEA EAX,s@TLSGD[1*EBX+0]
                     */
                    assert(reg == AX);
                    load_localgot(cdb);
                    code css;
                    css.Iflags = 0;
                    css.Iop = LEA;             // LEA
                    css.Irex = 0;
                    css.Irm = modregrm(0,AX,4);
                    css.Isib = modregrm(0,BX,5);
                    css.IFL1 = fl;
                    css.IEV1.Vsym = e.Vsym;
                    css.IEV1.Voffset = e.Voffset;
                    cdb.gen(&css);
                }
                return;
            }
            /* Generate:
             *      MOV reg,GS:[00000000]
             *      ADD reg, offset s@TLS_LE
             * for locals, and for globals:
             *      MOV reg,GS:[00000000]
             *      ADD reg, s@TLS_IE
             * note different fixup
             */
            int stack = 0;
            if (reg == STACK)
            {   regm_t retregs = ALLREGS;

                const regx = allocreg(cdb,retregs,TYoffset);
                reg = findreg(retregs);
                stack = 1;
            }

            code css;
            css.Irex = rex;
            css.Iop = 0x8B;
            css.Irm = modregrm(0, 0, BPRM);
            code_newreg(&css, reg);
            css.Iflags = CFgs;
            css.IFL1 = FL.const_;
            css.IEV1.Vuns = 0;
            cdb.gen(&css);               // MOV reg,GS:[00000000]

            if (e.Vsym.Sclass == SC.static_ || e.Vsym.Sclass == SC.locstat)
            {   // ADD reg, offset s
                cs.Irex = rex;
                cs.Iop = 0x81;
                cs.Irm = modregrm(3,0,reg & 7);
                if (reg & 8)
                    cs.Irex |= REX_B;
                cs.Iflags = CFoff;
                cs.IFL1 = fl;
                cs.IEV1.Vsym = e.Vsym;
                cs.IEV1.Voffset = e.Voffset;
            }
            else
            {   // ADD reg, s
                cs.Irex = rex;
                cs.Iop = 0x03;
                cs.Irm = modregrm(0,0,BPRM);
                code_newreg(&cs, reg);
                cs.Iflags = CFoff;
                cs.IFL1 = fl;
                cs.IEV1.Vsym = e.Vsym;
                cs.IEV1.Voffset = e.Voffset;
            }
            cdb.gen(&cs);                // ADD reg, xxxx

            if (stack)
            {
                cdb.genpush(reg);        // PUSH reg
                cdb.genadjesp(REGSIZE);
                cg.stackchanged = true;
            }
        }
        else if (config.exe & EX_windos)
        {
            if (I64)
            {
            Lwin64:
                assert(reg != STACK);
                cs.IEV1.Vsym = e.Vsym;
                cs.IEV1.Voffset = e.Voffset;
                cs.Iop = 0xB8 + (reg & 7);      // MOV Ereg,offset s
                if (reg & 8)
                    cs.Irex |= REX_B;
                cs.Iflags = CFoff;              // want offset only
                cs.IFL1 = fl;
                cdb.gen(&cs);
                break;
            }
            goto L4;
        }
        else
        {
            goto L4;
        }
}

        case FL.func:
            fl = FL.extern_;                  /* don't want PC relative addresses */
            goto L4;

        case FL.extern_:
            if (config.exe & EX_OSX64 && (e.Vsym.ty() & mTYthread))
                goto case FL.tlsdata;           // TLV descriptor, same as for a local thread variable
            if (config.exe & EX_posix && (e.Vsym.ty() & mTYthread))
            {
                if (log) printf("posix extern threaded\n");
                regm_t scratch = INSTR.ALLREGS & ~mask(reg);
                reg_t r = allocreg(cdb, scratch, TYoffset);
                uint ins = INSTR.systemmove(1,INSTR.tpidr_el0,r);  // MRS r,tpidr_el0
                cdb.gen1(ins);

                ins = INSTR.adr(1,0,reg);                          // ADRP reg,0<foo>
                cdb.gencs1(ins,0,fl,e.Vsym);

                ins = INSTR.ldr_imm_gen(1,reg,reg,0);              // LDR  reg,[reg]
                cdb.gencs1(ins,0,fl,e.Vsym);
                cdb.last.Iflags |= CF.add;

                cdb.gen1(INSTR.addsub_shift(1,0,0,0,reg,0,r,reg)); // ADD reg,r,reg
                return;
            }
//            if (config.exe & EX_WIN64 && e.Vsym.ty() & mTYthread)
//                goto Lwin64;
            goto L4;

        case FL.data:
            if (config.exe & EX_OSX64 && cg.AArch64)
            {
                if ((e.Vsym.ty() & mTYLINK) == mTYthread)
                    goto case FL.tlsdata;
            }
            goto case;
        case FL.udata:
        case FL.got:
        case FL.gotoff:
        case FL.csdata:
        L4:
            cs.IEV1.Vsym = e.Vsym;
            cs.IEV1.Voffset = e.Voffset;
        L3:
            if (reg == STACK)
            {   cg.stackchanged = true;
                cs.Iop = 0x68;              /* PUSH immed16                 */
                cdb.genadjesp(REGSIZE);
                cs.IFL1 = fl;
                cdb.gen(&cs);
            }
            else
            {
                uint ins = INSTR.adr(1,0,reg);                // ADRP reg,0<foo>
                cdb.gencs1(ins,0,fl,e.Vsym);

                import dmd.backend.machobj : MachObj_isGOTRef;
                // A function may be defined in another object, so reference it through the GOT;
                // the linker relaxes this when it turns out to be local
                const Symbol* sv = e.Vsym;
                const isFunc = tyfunc(sv.ty()) && (sv.Sclass == SC.global || sv.Sclass == SC.extern_ || sv.Sclass == SC.comdat);
                if (config.objfmt == OBJ_MACH && (MachObj_isGOTRef(sv) || isFunc))
                    ins = INSTR.ldr_imm_gen(1,reg,reg,0);      // LDR reg,[reg,#0<foo>@GOTPAGEOFF]
                else
                    ins = INSTR.addsub_imm(1,0,0,0,0,reg,reg); // ADD reg,reg,#0
                cdb.gencs1(ins,0,fl,e.Vsym);
                cdb.last.Iflags |= CF.add;

                if (e.Voffset)
                    genaddimm(cdb,reg,reg,e.Voffset);          // ADD reg,reg,#Voffset
            }
            break;

        case FL.reg:
            /* Allow this since the tree optimizer puts & in front of       */
            /* register doubles.                                            */
            goto L2;
        case FL.auto_:
        case FL.fast:
        case FL.bprel:
        case FL.fltreg:
            cg.reflocal = true;
            goto L2;
        case FL.para:
            cg.refparam = true;
        L2:
            if (reg == STACK)
            {   regm_t retregs = ALLREGS;

                const regx = allocreg(cdb,retregs,TYoffset);
                reg = findreg(retregs);
                loadea(cg,cdb,e,cs,LEA,reg,0,0,0);    // LEA reg,EA
                if (I64)
                    code_orrex(cdb.last(), REX_W);
                cdb.genpush(reg);               // PUSH reg
                cdb.genadjesp(REGSIZE);
                cg.stackchanged = true;
            }
            else
            {
                uint sh = 0;
                uint base = 0;
                cs.Iop = INSTR.addsub_imm(1,0,0,sh,base,cg.BP,reg); // ADD reg,BP,base
                cs.IFL1 = fl;
                cs.IEV1.Vsym = e.Vsym;
                cs.IEV1.Voffset = 0;
                cdb.gen(&cs);
                uint op = 0;    // add
                int off = cast(int)e.Voffset;
                if (off < 0)
                {
                    op = 1;     // sub
                    off = -off;
                }
                if (off >= 0x1000)
                {
                    enum R16 = 16;
                    movregconstant(cdb,R16,off,0);
                    // https://www.scs.stanford.edu/~zyedidia/arm64/add_addsub_shift.html
                    cdb.gen1(INSTR.addsub_shift(1,0,0,0,R16,0,reg,reg)); // ADD/SUB reg,reg,R16
                }
                else
                    // https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html#addsub_imm
                    cdb.gen1(INSTR.addsub_imm(1,op,0,sh,off,reg,reg)); // ADD/SUB reg,reg,Voffset
                // TODO AArch64 common subexpressions?
                //loadea(cdb,e,cs,LEA,reg,0,0,0);   // LEA reg,EA
            }
            break;

        default:
            debug
            {
                elem_print(e);
                printf("e.fl = %s\n", fl_str(el_fl(e)));
            }
            assert(0);
    }
}

/******************
 * OPneg, OPsqrt
 */

@trusted
void cdneg(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdneg()\n");
    //elem_print(e);
    if (pretregs == 0)
    {
        codelem(cg,cdb,e.E1,pretregs,false);
        return;
    }
    const tyml = tybasic(e.E1.Ety);
    const sz = _tysize[tyml];
    bool isPair = isRegisterPair(true, tyml, 0);

    if (tyfloating(tyml) && !isPair && sz <= 8)
    {
        // the operand is only read, as the result goes to Vd
        regm_t retregs1 = INSTR.FLOATREGS;
        codelem(cg,cdb,e.E1,retregs1,true);
        const Vn = findreg(retregs1);
        regm_t retregs = pretregs & INSTR.FLOATREGS;
        if (retregs == 0)
            retregs = INSTR.FLOATREGS;
        const Vd = allocreg(cdb,retregs,tyml);
        const ftype = INSTR.szToFtype(sz);
        cdb.gen1(e.Eoper == OPsqrt ? INSTR.fsqrt_float(ftype, Vn, Vd)    // FSQRT Vd,Vn
                                   : INSTR.fneg_float(ftype, Vn, Vd));   // FNEG Vd,Vn
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }
    if (tyfloating(tyml))
    {
        regm_t retregs = pretregs & INSTR.FLOATREGS;
        if (retregs == 0)                   /* if no return regs speced     */
                                            /* (like if wanted flags only)  */
            retregs = INSTR.FLOATREGS;      // give us some
        codelem(cg,cdb,e.E1,retregs,false);
        getregs(cdb,retregs);               // retregs will be destroyed

        if (e.Eoper == OPsqrt)
        {
            assert(!isPair && sz <= 8);
            const Vn = findreg(retregs);
            cdb.gen1(INSTR.fsqrt_float(INSTR.szToFtype(sz), Vn, Vn));   // FSQRT Vn,Vn
        }
        else if (isPair)
        {
            const szx = sz / 2;
            assert(szx != 16);              // TODO AArch64 128 bit floats
            const reg_t reglsw = findreg(retregs & INSTR.LSW);
            const reg_t regmsw = findreg(retregs & INSTR.MSW);
            const ftype = INSTR.szToFtype(szx);
            cdb.gen1(INSTR.fneg_float(ftype, reglsw, reglsw)); // fneg reglsw,reglsw
            cdb.gen1(INSTR.fneg_float(ftype, regmsw, regmsw)); // fneg regmsw,regmsw
        }
        else if (sz == 16)                  // 128 bit float
        {
            /* Generate:
                FMOV Xn,Vn.d[1] // upper 64 bits
                EOR  Xn,Xn,#0x8000_0000_0000_0000  // toggle sign bit
                FMOV Vn.d[1],Xn // store upper 64 bits
             */
            const Vn = findreg(retregs);
            // Alloc Xn
            regm_t retregsx = cg.allregs;
            const Xn = allocreg(cdb,retregsx,TYllong); // scratch register Xn
            // https://www.scs.stanford.edu/~zyedidia/arm64/fmov_float_gen.html
            cdb.gen1(INSTR.fmov_float_gen(1,2,1,6,Vn,Xn)); // Top half of 128-bit to 64-bit
            uint N, immr, imms;
            if (!encodeNImmrImms(0x8000_0000_0000_0000,N,immr,imms)) assert(0);
            uint sf = 1, opc = 2;
            cdb.gen1(INSTR.log_imm(sf,opc,N,immr,imms,Xn,Xn)); // https://www.scs.stanford.edu/~zyedidia/arm64/eor_log_imm.html
            cdb.gen1(INSTR.fmov_float_gen(1,2,1,7,Xn,Vn)); // 64-bit to top half of 128-bit
        }
        else
        {
            const Vn = findreg(retregs);
            const ftype = INSTR.szToFtype(sz);
            cdb.gen1(INSTR.fneg_float(ftype, Vn, Vn));
        }
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }


    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   // if no return regs speced
        retregs = cg.allregs;           // give us some
    codelem(cg,cdb,e.E1,retregs,false);
    getregs(cdb,retregs);               // retregs will be destroyed
    const Rm = findreg(retregs);

    assert(!isPair);

    /* NEG  https://www.scs.stanford.edu/~zyedidia/arm64/neg_sub_addsub_shift.html
     * NEGS https://www.scs.stanford.edu/~zyedidia/arm64/negs_subs_addsub_shift.html
     */

    uint sf = sz == 8;
    uint S = (pretregs & mPSW) != 0;  // NEG/NEGS
    cdb.gen1(INSTR.addsub_shift(sf,1,S,0,Rm,0,31,Rm)); // NEG/NEGS <Rm>,<Rm>

    pretregs &= ~mPSW;             // flags already set
    fixresult(cg,cdb,e,retregs,pretregs);
}

/******************
 * Absolute value operator, OPabs
 */


@trusted
void cdabs(ref CGstate cg, ref CodeBuilder cdb,elem* e, ref regm_t pretregs)
{
    //printf("cdabs(e = %p, pretregs = %s)\n", e, regm_str(pretregs));
    if (pretregs == 0)
    {
        codelem(cg,cdb,e.E1,pretregs,false);
        return;
    }
    const tyml = tybasic(e.E1.Ety);
    const sz = _tysize[tyml];
    if (tyfloating(tyml))
    {
        regm_t retregs = pretregs & INSTR.FLOATREGS;
        if (retregs == 0)                   /* if no return regs speced     */
                                            /* (like if wanted flags only)  */
            retregs = INSTR.FLOATREGS;      // give us some
        codelem(cg,cdb,e.E1,retregs,false);
        getregs(cdb,retregs);               // retregs will be destroyed

        const Vn = findreg(retregs);

        if (sz == 16)                   // 128 bit float
        {
            /* Generate:
                FMOV Xn,Vn.d[1] // upper 64 bits
                AND  Xn,Xn,#0x7FFF_FFFF_FFFF_FFFF  // clear sign bit
                FMOV Vn.d[1],Xn // store upper 64 bits
             */
            // Alloc Xn
            regm_t retregsx = cg.allregs;
            const Xn = allocreg(cdb,retregsx,TYllong); // scratch register Xn
            // https://www.scs.stanford.edu/~zyedidia/arm64/fmov_float_gen.html
            cdb.gen1(INSTR.fmov_float_gen(1,2,1,6,Vn,Xn)); // Top half of 128-bit to 64-bit
            uint N, immr, imms;
            if (!encodeNImmrImms(0x7FFF_FFFF_FFFF_FFFF,N,immr,imms)) assert(0);
            uint sf = 1, opc = 0;
            cdb.gen1(INSTR.log_imm(sf,opc,N,immr,imms,Xn,Xn)); // https://www.scs.stanford.edu/~zyedidia/arm64/eor_log_imm.html
            cdb.gen1(INSTR.fmov_float_gen(1,2,1,7,Xn,Vn)); // 64-bit to top half of 128-bit
        }
        else
        {
            const ftype = INSTR.szToFtype(sz);
            cdb.gen1(INSTR.fabs_float(ftype, Vn, Vn));
        }
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }

    const posregs = cg.allregs;
    regm_t retregs1 = posregs;
    codelem(cg,cdb,e.E1,retregs1,false);

    regm_t retregs = pretregs & cg.allregs;
    if (retregs == 0)                   /* if no return regs speced     */
                                        /* (like if wanted flags only)  */
        retregs = INSTR.ALLREGS & posregs;    // give us some
    reg_t Rd = allocreg(cdb, retregs, tyml);

    const Rn = findreg(retregs1);

    /* CMP https://www.scs.stanford.edu/~zyedidia/arm64/cmp_subs_addsub_imm.html
     * CMP Rn,0
     */

    uint sf = sz == 8;
    uint op = 1;
    uint S = 1;
    uint sh = 0;
    uint imm12 = 0;
    uint ins = (sf     << 31) |
               (op     << 30) |
               (S      << 29) |
               (0x22   << 23) |
               (sh     << 22) |
               (imm12  << 10) |
               (Rn     <<  5) |
                0x1F;
    cdb.gen1(ins);

    /* CNEG https://www.scs.stanford.edu/~zyedidia/arm64/cneg_csneg.html
     * CNEG Rd,Rn,lt
     */
    op = 1;
    S = 0;
    uint Rm = Rn;
    uint cond = 0xA;     // GE, as CNEG Rd,Rn,lt is CSNEG Rd,Rn,Rn,ge
    uint o2 = 1;
    ins = (sf     << 31) |
          (op     << 30) |
          (S      << 29) |
          (0xD4   << 21) |
          (Rm     << 16) |
          (cond   << 12) |
          (0      << 11) |
          (o2     << 10) |
          (Rn     <<  5) |
           Rd;
    cdb.gen1(ins);

    pretregs &= ~mPSW;             // flags already set
    fixresult(cg,cdb,e,retregs,pretregs);
}

/**************************
 * Post increment and post decrement.
 * OPpostinc, OPpostdec
 */
@trusted
void cdpost(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("cdpost(pretregs = %s)\n", regm_str(pretregs));
    //elem_print(e);
    const op = e.Eoper;                      // OPxxxx
    if (pretregs == 0)                       // if nothing to return
    {
        cdaddass(cg,cdb,e,pretregs);
        return;
    }

    const tym_t tyml = tybasic(e.E1.Ety);
    if (tycomplex(tyml))
    {
        complexPost(cg, cdb, e, pretregs);
        return;
    }
    if (tyfloating(tyml))
    {
        floatPost(cg, cdb, e, pretregs);
        return;
    }
    if (0 && tyxmmreg(tyml)) // TODO AArch64
    {
        xmmpost(cg,cdb,e,pretregs);
        return;
    }

    const sz = _tysize[tyml];
    elem* e2 = e.E2;
    assert(e2.Eoper == OPconst);

    regm_t possregs = cg.allregs;
    code cs;
    getlvalue(cg,cdb,cs,e.E1,0);
    freenode(e.E1);
    if (cs.reg != NOREG && pretregs == mPSW)
    {
        gentstreg(cdb,cs.reg,sz == 8);          // CMP cs.reg,#0

        // If lvalue is a register variable, we must mark it as modified
        getregs(cdb,mask(cs.reg));

        const n = e2.Vint;
        uint opx = e.Eoper == OPpostinc ? 0 : 1;
        uint ins = INSTR.addsub_imm(sz == 8,opx,0,0,n,cs.reg,cs.reg); // ADD/SUB cs.reg,cs.reg,n);
        cdb.gen1(ins);
        freenode(e2);
        return;
    }
    else if (sz <= REGSIZE)
    {
        regm_t idxregs = idxregm(cs);         // mask of index regs used
        regm_t retregs = possregs & ~idxregs & pretregs;
        if (retregs == 0)
            retregs = possregs & ~idxregs;

        const reg = allocreg(cdb,retregs,TYint);

        loadFromEA(cs,reg,sz == 8 ? 8 : 4,sz);

        cdb.gen(&cs);                     // LDR reg,EA

        if (pretregs & mPSW)
        {
            gentstreg(cdb,reg,sz == 8);   // CMP reg,#0
            pretregs &= ~mPSW;
        }

        /* If lvalue is a register variable, we must mark it as modified */
        getregs(cdb,mask(reg) | (cs.reg != NOREG ? mask(cs.reg) : 0));

        const n = e2.Vint;
        uint opx = e.Eoper == OPpostinc ? 0 : 1;
        uint ins = INSTR.addsub_imm(sz == 8,opx,0,0,n,reg,reg); // ADD/SUB cs.reg,cs.reg,n);
        cdb.gen1(ins);

        storeToEA(cs,reg,sz);
        cdb.gen(&cs);                        // STR reg,EA

        opx ^= 1;
        cdb.gen1(INSTR.addsub_imm(sz == 8,opx,0,0,n,reg,reg)); // SUB/ADD cs.reg,cs.reg,n);

        freenode(e2);
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
    }
    else if (0 && sz == 2 * REGSIZE)
    {
    /+    regm_t retregs = cg.allregs & ~idxregs & pretregs;
        if ((retregs & INSTR.LSW) == 0)
                retregs |= INSTR.LSW & ~idxregs;
        if ((retregs & INSTR.MSW) == 0)
                retregs |= INSTR.ALLREGS & INSTR.MSW;
        assert(retregs & INSTR.MSW && retregs & INSTR.LSW);
        const reg = allocreg(cdb,retregs,tyml);
        uint sreg = findreg(retregs & INSTR.LSW);
        cs.Iop = 0x8B;
        cs.Irm |= modregrm(0,sreg,0);
        cdb.gen(&cs);                   // MOV sreg,EA
        NEWREG(cs.Irm,reg);
        getlvalue_msw(cs);
        cdb.gen(&cs);                   // MOV reg,EA+2
        cs.Iop = 0x81;
        cs.Irm &= ~cast(int)modregrm(0,7,0);     /* reg field = 0 for ADD        */
        if (op == OPpostdec)
            cs.Irm |= modregrm(0,5,0);  /* SUB                          */
        getlvalue_lsw(cs);
        cs.IFL2 = FL.const_;
        cs.IEV2.Vlong = e2.Vlong;
        cdb.gen(&cs);                   // ADD/SUB EA,const
        code_orflag(cdb.last(),CFpsw);
        getlvalue_msw(cs);
        cs.IEV2.Vlong = 0;
        if (op == OPpostinc)
            cs.Irm ^= modregrm(0,2,0);  /* ADC                          */
        else
            cs.Irm ^= modregrm(0,6,0);  /* SBB                          */
        cs.IEV2.Vlong = cast(targ_long)(e2.Vullong >> (REGSIZE * 8));
        cdb.gen(&cs);                   // ADC/SBB EA,0
        freenode(e2);
        fixresult(cg,cdb,e,retregs,pretregs);
        return;
     +/
    }
    else
    {
        assert(0);
    }
}

/******************************
 * Do OPpostinc and OPpostdec on floating point lvalue
 */
@trusted
private
void floatPost(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("floatPost(pretregs = %s)\n", regm_str(pretregs));
    //elem_print(e);

    // Much similarity to xmmpost()

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    const tym_t ty1 = tybasic(e.E1.Ety);
    const sz = _tysize[ty1];
    assert(sz <= 8);            // TODO AArch64 16 byte floats
    const ftype = INSTR.szToFtype(sz);

    regm_t retregs;
    reg_t reg;
    bool regvar = false;
    if (config.flags4 & CFG4optimized)
    {
        // Be careful of cases like (x = x+x+x). We cannot evaluate in
        // x if x is in a register.
        reg_t varreg;
        regm_t varregm;
        if (isregvar(e1,varregm,varreg) &&    // if lvalue is register variable
            doinreg(e1.Vsym,e2)         // and we can compute directly into it
           )
        {
            regvar = true;
            retregs = varregm;
            reg = varreg;               // evaluate directly in target register
            getregs(cdb,retregs);       // destroy these regs
        }
    }

    code cs;
    if (!regvar)
    {
        getlvalue(cg,cdb,cs,e1,0,RM.rw);                // get EA
        retregs = INSTR.FLOATREGS & ~pretregs;
        if (!retregs)
            retregs = INSTR.FLOATREGS;
        reg = allocreg(cdb,retregs,ty1);
        loadFromEA(cs,reg,sz == 8 ? 8 : 4,sz);
        cdb.gen(&cs);
    }

    if (regvar && pretregs == mPSW)
    {
        tstresult(cg, cdb, mask(reg),ty1,false);

        // If lvalue is a register variable, mark it as modified
        getregs(cdb,retregs);

        regm_t vretregs = INSTR.FLOATREGS & ~mask(cs.reg);
        reg_t vreg = allocreg(cdb,vretregs,ty1);
        double value = sz == 8 ? e2.Vdouble : e2.Vfloat;
        loadFloatRegConst(cdb,vreg,value,sz);                   // FMOV vreg,value

        switch (e.Eoper)
        {
            case OPpostinc:
                cdb.gen1(INSTR.fadd_float(ftype,vreg,reg,reg)); // FADD Rd,Rn,Rm
                break;

            case OPpostdec:
                cdb.gen1(INSTR.fsub_float(ftype,vreg,reg,reg)); // FSUB Rd,Rn,Rm
                break;

            default:
                assert(0);
        }

        freenode(e2);
        return;
    }

    // Result register
    regm_t resultregs = INSTR.FLOATREGS & pretregs & ~retregs;
    if (!resultregs)
        resultregs = INSTR.FLOATREGS & ~retregs;
    const resultreg = allocreg(cdb,resultregs, ty1);

    cdb.gen1(INSTR.fmov(ftype,reg,resultreg));  // FMOV resultreg,reg

    regm_t vretregs = INSTR.FLOATREGS & ~mask(reg) & ~mask(resultreg);
    reg_t vreg = allocreg(cdb,vretregs,ty1);
    double value = sz == 8 ? e2.Vdouble : e2.Vfloat;
    loadFloatRegConst(cdb,vreg,value,sz);       // FMOV vreg,value

    switch (e.Eoper)
    {
        case OPpostinc:
            cdb.gen1(INSTR.fadd_float(ftype,vreg,reg,reg)); // FADD Rd,Rn,Rm
            break;

        case OPpostdec:
            cdb.gen1(INSTR.fsub_float(ftype,vreg,reg,reg)); // FSUB Rd,Rn,Rm
            break;

        default:
            assert(0);
    }

    if (!regvar)
    {
        storeToEA(cs,reg,sz);
        cdb.gen(&cs);                         // STR reg,EA
    }

    if (e1.Ecount ||                          // if lvalue is a CSE or
        regvar)                               // rvalue can't be a CSE
    {
        getregs_imm(cdb,retregs);             // necessary if both lvalue and
                                              //  rvalue are CSEs (since a reg
                                              //  can hold only one e at a time)
        cssave(e1,retregs,!OTleaf(e1.Eoper)); // if lvalue is a CSE
    }

    fixresult(cg,cdb,e,resultregs,pretregs);
    freenode(e1);
}

/******************************
 * Do OPpostinc and OPpostdec on floating point lvalue
 */
@trusted
private
void complexPost(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    //printf("complexPost(pretregs = %s)\n", regm_str(pretregs));
    //elem_print(e);

    // Much similarity to floatPost()

    elem* e1 = e.E1;
    elem* e2 = e.E2;
    const tym_t ty1 = tybasic(e.E1.Ety);
    const sz = _tysize[ty1] / 2;
    assert(sz <= 8);            // TODO AArch64 16 byte floats
    const ftype = INSTR.szToFtype(sz);

    regm_t retregs;
    reg_t reg;
    reg_t regmsw;
    bool regvar = false;
    if (config.flags4 & CFG4optimized)
    {
        // Be careful of cases like (x = x+x+x). We cannot evaluate in
        // x if x is in a register.
        reg_t varreg;
        regm_t varregm;
        if (isregvar(e1,varregm,varreg) &&    // if lvalue is register variable
            doinreg(e1.Vsym,e2)         // and we can compute directly into it
           )
        {
            regvar = true;
            retregs = varregm;
            reg = varreg;               // evaluate directly in target register
            regmsw = findreg(varregm & INSTR.MSW);
            getregs(cdb,retregs);       // destroy these regs
        }
    }

    code cs;
    if (!regvar)
    {
        getlvalue(cg,cdb,cs,e1,0,RM.rw);                // get EA
        retregs = INSTR.FLOATREGS & ~pretregs;
        if (!retregs)
            retregs = INSTR.FLOATREGS;
        allocreg(cdb,retregs,ty1);
        reg = findreg(retregs & INSTR.LSW);
        loadFromEA(cs,reg,sz == 8 ? 8 : 4,sz);
        cdb.gen(&cs);
        regmsw = findreg(retregs & INSTR.MSW);
        cs.IEV1.Voffset += sz;
        loadFromEA(cs,regmsw,sz == 8 ? 8 : 4,sz);
        cdb.gen(&cs);                           // consider using LDP regmsw,reg,[EA]
        cs.IEV1.Voffset -= sz;
    }

    if (regvar && pretregs == mPSW)
    {
        tstresult(cg,cdb,retregs,ty1,false);

        // If lvalue is a register variable, mark it as modified
        getregs(cdb,retregs);

        regm_t vretregs = INSTR.FLOATREGS & ~retregs;
        reg_t vreg = allocreg(cdb,vretregs,ty1);
        loadFloatRegConst(cdb,vreg,1,sz);                   // FMOV vreg,value

        switch (e.Eoper)
        {
            case OPpostinc:
                cdb.gen1(INSTR.fadd_float(ftype,vreg,reg,reg)); // FADD Rd,Rn,Rm
                break;

            case OPpostdec:
                cdb.gen1(INSTR.fsub_float(ftype,vreg,reg,reg)); // FSUB Rd,Rn,Rm
                break;

            default:
                assert(0);
        }

        freenode(e2);
        return;
    }

    // Result register pair
    regm_t resultregs = INSTR.FLOATREGS & pretregs & ~retregs;
    if (!resultregs)
        resultregs = INSTR.FLOATREGS & ~retregs;
    allocreg(cdb,resultregs, ty1);
    reg_t resultreg = findreg(resultregs & INSTR.LSW);
    reg_t resultregmsw = findreg(resultregs & INSTR.MSW);

    cdb.gen1(INSTR.fmov(ftype,reg,resultreg));  // FMOV resultreg,reg
    cdb.gen1(INSTR.fmov(ftype,regmsw,resultregmsw));  // FMOV resultreg,reg

    regm_t vretregs = INSTR.FLOATREGS & ~retregs & ~resultregs;
    reg_t vreg = allocreg(cdb,vretregs,ty1);
    loadFloatRegConst(cdb,vreg,1,sz);       // FMOV vreg,value

    switch (e.Eoper)
    {
        case OPpostinc:
            cdb.gen1(INSTR.fadd_float(ftype,vreg,reg,reg)); // FADD Rd,Rn,Rm
            break;

        case OPpostdec:
            cdb.gen1(INSTR.fsub_float(ftype,vreg,reg,reg)); // FSUB Rd,Rn,Rm
            break;

        default:
            assert(0);
    }

    if (!regvar)
    {
        storeToEA(cs,reg,sz);
        cdb.gen(&cs);                         // STR reg,EA
        cs.IEV1.Voffset += sz;
        storeToEA(cs,regmsw,sz);
        cdb.gen(&cs);                         // STR regmsw,EA
    }

    if (e1.Ecount ||                          // if lvalue is a CSE or
        regvar)                               // rvalue can't be a CSE
    {
        getregs_imm(cdb,retregs);             // necessary if both lvalue and
                                              //  rvalue are CSEs (since a reg
                                              //  can hold only one e at a time)
        cssave(e1,retregs,!OTleaf(e1.Eoper)); // if lvalue is a CSE
    }

    fixresult(cg,cdb,e,resultregs,pretregs);
    freenode(e1);
}

// cddctor
// cdddtor

/*****************************************
 */

@trusted
void cdhalt(ref CGstate cg, ref CodeBuilder cdb,elem* e,ref regm_t pretregs)
{
    assert(pretregs == 0);

    // https://www.scs.stanford.edu/~zyedidia/arm64/hlt.html
    uint imm16 = 0;
    uint ins = (0xD4  << 24) |
               (2     << 21) |
               (imm16 <<  5) |
               (0     <<  1) |
                0;
    cdb.gen1(ins);
}
