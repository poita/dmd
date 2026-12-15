/**
 * Transition from intermediate representation to code generator
 *
 * Compiler implementation of the
 * $(LINK2 https://www.dlang.org, D programming language).
 *
 * Copyright:   Copyright (C) 1984-1998 by Symantec
 *              Copyright (C) 2000-2026 by The D Language Foundation, All Rights Reserved
 * Authors:     $(LINK2 https://www.digitalmars.com, Walter Bright)
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/dout.d, backend/dout.d)
 * Documentation:  https://dlang.org/phobos/dmd_backend_dout.html
 * Coverage:    https://codecov.io/gh/dlang/dmd/src/master/compiler/src/dmd/backend/dout.d
 */

module dmd.backend.dout;

import core.stdc.stdio;
import core.stdc.string;

import dmd.backend.backconfig : debugb, debugy;
import dmd.backend.barray;
import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.cgcv;
import dmd.backend.code;
import dmd.backend.x86.code_x86;
import dmd.backend.dt;
import dmd.backend.el;
import dmd.backend.global : REGSIZE, _align, size, symboldata;
import dmd.backend.blockopt : block_compbcount, block_pred, blocklist_free, BlockOpt, blockopt, bo;
import dmd.backend.cgelem : doptelem;
import dmd.backend.debugprint : WRfunc;
import dmd.backend.ee : eecontext_convs;
import dmd.backend.go;
import dmd.backend.symbol : symbol_generate, symbol_print, globsym;
import dmd.backend.x86.cod3 : cod3_thunk;
import dmd.backend.inliner;
import dmd.backend.obj;
import dmd.backend.oper;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;

nothrow:
@safe:
private:

// Determine if this Symbol is stored in a COMDAT
@trusted public
bool symbol_iscomdat2(Symbol* s)
{
    return s.Sclass == SC.comdat ||
        config.flags2 & CFG2comdat && s.Sclass == SC.inline ||
        config.flags4 & CFG4allcomdat && s.Sclass == SC.global;
}

/***********************************
 * Output function thunk.
 */
@trusted public
void outthunk(Symbol* sthunk, Symbol* sfunc, uint p, tym_t thisty,
        targ_size_t d, int i, targ_size_t d2)
{
    sthunk.Sseg = cseg;
    cod3_thunk(sthunk,sfunc,p,thisty,cast(uint)d,i,cast(uint)d2);
    sthunk.Sfunc.Fflags &= ~Fpending;
    sthunk.Sfunc.Fflags |= Foutput;   /* mark it as having been output */
}


/// How many data symbols `outdata` has written
public __gshared size_t dataSymbolsWritten;

/***************************
 * Write out statically allocated data.
 * Params:
 *      s = symbol's Sdt data to be output
 */
@trusted public
void outdata(Symbol* s)
{
    ++dataSymbolsWritten;
    int seg;
    targ_size_t offset;
    int flags;
    const int codeseg = cseg;

    symbol_debug(s);

    debug
    debugy && printf("outdata('%s')\n",s.Sident.ptr);

    //printf("outdata('%s', ty=%s)\n",s.Sident.ptr,tym_str(s.Stype.Tty));
    //symbol_print(*s);

    // Data segment variables are always live on exit from a function
    s.Sflags |= SFLlivexit;

    dt_t* dtstart = s.Sdt;
    s.Sdt = null;                      // it will be free'd
    targ_size_t datasize = 0;
    tym_t ty = s.ty();
    if (ty & mTYexport && config.wflags & WFexpdef && s.Sclass != SC.static_)
        objmod.export_symbol(s,0);        // export data definition
    for (dt_t* dt = dtstart; dt; dt = dt.DTnext)
    {
        //printf("\tdt = %p, dt = %d\n",dt,dt.dt);
        switch (dt.dt)
        {   case DT.abytes:
            {   // Put out the data for the string, and
                // reserve a spot for a pointer to that string
                datasize += size(dt.Dty);      // reserve spot for pointer to string
                if (tybasic(dt.Dty) == TYcptr)
                {   dt.DTseg = codeseg;
                    dt.DTabytes += Offset(codeseg);
                    goto L1;
                }
                else if (tybasic(dt.Dty) == TYfptr &&
                         dt.DTpbytes.length > config.threshold)
                {
                L1:
                    objmod.write_bytes(SegData[dt.DTseg],dt.DTpbytes);
                    break;
                }
                else
                {
                    alignOffset(CDATA, 1 << dt.DTalign);
                    dt.DTabytes += objmod.data_readonly(dt.DTpbytes,&dt.DTseg);
                }
                break;
            }

            case DT.ibytes:
                datasize += dt.DTn;
                break;

            case DT.nbytes:
                //printf("DT.nbytes %d\n", cast(int)dt.DTpbytes.length);
                datasize += dt.DTpbytes.length;
                break;

            case DT.azeros:
                /* A block of zeros
                 */
                //printf("DT.azeros %d\n", dt.DTazeros);
                datasize += dt.DTazeros;
                if (dt == dtstart && !dt.DTnext && s.Sclass != SC.comdat &&
                    (s.Sseg == UNKNOWN || s.Sseg <= UDATA))
                {   /* first and only, so put in BSS segment
                     */
                    switch (ty & mTYLINK)
                    {
                        case mTYcs:
                            s.Sseg = codeseg;
                            Offset(codeseg) = _align(datasize,Offset(codeseg));
                            s.Soffset = Offset(codeseg);
                            Offset(codeseg) += datasize;
                            s.Sfl = FL.csdata;
                            break;

                        case mTYthreadData:
                            assert(config.objfmt == OBJ_MACH && I64);
                            goto case;
                        case mTYthread:
                        {   seg_data* pseg = objmod.tlsseg_bss();
                            s.Sseg = pseg.SDseg;
                            objmod.data_start(s, datasize, pseg.SDseg);
                            objmod.lidata(pseg.SDseg, pseg.SDoffset, datasize);
                            s.Sfl = FL.tlsdata;
                            break;
                        }

                        default:
                            s.Sseg = UDATA;
                            objmod.data_start(s,datasize,UDATA);
                            objmod.lidata(s.Sseg,s.Soffset,datasize);
                            s.Sfl = FL.udata;           // uninitialized data
                            break;
                    }
                    assert(s.Sseg && s.Sseg != UNKNOWN);
                    if (s.Sclass == SC.global || s.Sclass == SC.static_) // if a pubdef to be done
                        objmod.pubdefsize(s.Sseg,s,s.Soffset,datasize);   // do the definition
                    if (config.fulltypes &&
                        !(s.Sclass == SC.static_ && funcsym_p)) // not local static
                    {
                        if (config.objfmt == OBJ_ELF || config.objfmt == OBJ_MACH)
                            dwarf_outsym(s);
                        else
                            cv_outsym(s);
                    }
                    goto Lret;
                }
                break;

            case DT.common:
                assert(!dt.DTnext);
                outcommon(s,dt.DTazeros);
                goto Lret;

            case DT.xoff:
            {   Symbol* sb = dt.DTsym;

                if (tyfunc(sb.ty()))
                {
                }
                else if (sb.Sdt)               // if initializer for symbol
{ if (!s.Sseg) s.Sseg = DATA;
                    outdata(sb);                // write out data for symbol
}
            }
                goto case;
            case DT.coff:
                datasize += size(dt.Dty);
                break;
            default:
                debug
                printf("dt = %p, dt = %d\n",dt,dt.dt);
                assert(0);
        }
    }

    if (s.Sclass == SC.comdat)          // if initialized common block
    {
        seg = objmod.comdatsize(s, datasize);
        switch (ty & mTYLINK)
        {
            case mTYfar:                // if far data
                s.Sfl = FL.fardata;
                break;

            case mTYcs:
                s.Sfl = FL.csdata;
                break;

            case mTYnear:
            case 0:
                s.Sfl = FL.data;        // initialized data
                break;

            case mTYthread:
                s.Sfl = FL.tlsdata;
                break;

            case mTYweakLinkage:
                s.Sfl = FL.data;        // initialized data
                break;

            default:
                assert(0);
        }
    }
    else
    {
      switch (ty & mTYLINK)
      {
        case mTYcs:
            seg = codeseg;
            Offset(codeseg) = _align(datasize,Offset(codeseg));
            s.Soffset = Offset(codeseg);
            s.Sfl = FL.csdata;
            break;

        case mTYthreadData:
        {
            assert(config.objfmt == OBJ_MACH && I64);

            /* The initializer for the TLS goes into the __thread_data section
             */
            seg_data* pseg = objmod.tlsseg_data();
            s.Sseg = pseg.SDseg;
            objmod.data_start(s, datasize, s.Sseg);
            seg = pseg.SDseg;
            s.Sfl = FL.tlsdata;
            break;
        }
        case mTYthread:
        {
            seg_data* pseg = objmod.tlsseg();
            s.Sseg = pseg.SDseg;
            objmod.data_start(s, datasize, s.Sseg);
            seg = pseg.SDseg;
            s.Sfl = FL.tlsdata;
            break;
        }
        case mTYnear:
        case 0:
            if (
                s.Sseg == 0 ||
                s.Sseg == UNKNOWN)
                s.Sseg = DATA;
            seg = objmod.data_start(s,datasize,DATA);
            s.Sfl = FL.data;            // initialized data
            break;

        default:
            assert(0);
      }
    }
    if (s.Sseg == UNKNOWN && (config.objfmt == OBJ_ELF || config.objfmt == OBJ_MACH))
        s.Sseg = seg;
    else
        seg = s.Sseg;

    if (s.Sclass == SC.global || s.Sclass == SC.static_)
        objmod.pubdefsize(seg,s,s.Soffset,datasize);    /* do the definition            */

    assert(s.Sseg != UNKNOWN);
    if (config.fulltypes &&
        !(s.Sclass == SC.static_ && funcsym_p)) // not local static
    {
        if (config.objfmt == OBJ_ELF || config.objfmt == OBJ_MACH)
            dwarf_outsym(s);
        else
            cv_outsym(s);
    }

    /* Go back through list, now that we know its size, and send out    */
    /* the data.                                                        */

    offset = s.Soffset;

    dt_writeToObj(objmod, dtstart, seg, offset);
    Offset(seg) = offset;
Lret:
    dt_free(dtstart);
}


/********************************************
 * Write dt list to Object file.
 * Params:
 *      objmod = reference to object file
 *      dt = data to write
 *      seg = segment to write it to
 *      offset = starting offset in segment - will get updated to reflect ending offset
 */

@trusted private
void dt_writeToObj(Obj objmod, dt_t* dt, int seg, ref targ_size_t offset)
{
    for (; dt; dt = dt.DTnext)
    {
        CF cfFlags = CF.zero;
        if (tyreg(dt.Dty))
            cfFlags = CF.off;
        else
            cfFlags = CF.off | CF.seg;

        switch (dt.dt)
        {
            case DT.abytes:
                if (I64)
                    cfFlags |= CF.offset64;
                if (tybasic(dt.Dty) == TYcptr)
                    objmod.reftocodeseg(seg,offset,dt.DTabytes);
                else
                {
                    assert((config.exe & EX_posix) ||
                           (dt.DTseg == DATA || dt.DTseg == CDATA));
                    objmod.reftodatseg(seg,offset,dt.DTabytes,dt.DTseg,cfFlags);
                }
                offset += size(dt.Dty);
                break;

            case DT.ibytes:
                objmod.bytes(seg,offset,dt.DTdata[0 .. dt.DTn]);
                offset += dt.DTn;
                break;

            case DT.nbytes:
                objmod.bytes(seg,offset,dt.DTpbytes);
                offset += dt.DTpbytes.length;
                break;

            case DT.azeros:
                //printf("objmod.lidata(seg = %d, offset = %d, azeros = %d)\n", seg, offset, dt.DTazeros);
                SegData[seg].SDoffset = offset;
                objmod.lidata(seg,offset,dt.DTazeros);
                offset = SegData[seg].SDoffset;
                break;

            case DT.xoff:
                if (I64 && tysize(dt.Dty) == 8)
                    cfFlags |= CF.offset64;
                offset += objmod.reftoident(seg,offset,dt.DTsym,dt.DToffset,cfFlags);
                break;

            case DT.coff:
                objmod.reftocodeseg(seg,offset,dt.DToffset);
                offset += _tysize[TYint];
                break;

            default:
                //printf("dt = %p, dt = %d\n",dt,dt.dt);
                assert(0);
        }
    }
}


/******************************
 * Output n bytes of a zero common block, n > 0.
 * Params:
 *      s = Symbol of common block
 */

@trusted
private
void outcommon(Symbol* s,targ_size_t n)
{
    //printf("outcommon('%s',%d)\n",s.Sident.ptr,n);
    if (n != 0)
    {
        assert(s.Sclass == SC.global);
        if (s.ty() & mTYcs) // if store in code segment
        {
            /* COMDEFs not supported in code segment
             * so put them out as initialized 0s
             */
            auto dtb = DtBuilder(0);
            dtb.nzeros(cast(uint)n);
            s.Sdt = dtb.finish();
            outdata(s);
        }
        else if (s.ty() & mTYthread) // if store in thread local segment
        {
            if (config.objfmt == OBJ_ELF)
            {
                s.Sclass = SC.comdef;
                objmod.common_block(s, 0, n, 1);
            }
            else
            {
                /* COMDEFs not supported in tls segment
                 * so put them out as COMDATs with initialized 0s
                 */
                s.Sclass = SC.comdat;
                auto dtb = DtBuilder(0);
                dtb.nzeros(cast(uint)n);
                s.Sdt = dtb.finish();
                outdata(s);
            }
        }
        else
        {
            s.Sclass = SC.comdef;
            objmod.common_block(s, 0, n, 1);
        }
        if (config.fulltypes)
        {
            if (config.objfmt == OBJ_ELF || config.objfmt == OBJ_MACH)
                dwarf_outsym(s);
            else
                cv_outsym(s);
        }
    }
}

/*************************************
 * Mark Symbol `s` as going into a read-only segment.
 */

@trusted public
void out_readonly(Symbol* s)
{
    if (config.flags2 & CFG2noreadonly)
        return;
    if (config.objfmt == OBJ_ELF || config.objfmt == OBJ_MACH)
    {
        /* Cannot have pointers in CDATA when compiling PIC code, because
         * they require dynamic relocations of the read-only segment.
         * Instead use the .data.rel.ro section.
         * https://issues.dlang.org/show_bug.cgi?id=11171
         */
        if (config.flags3 & CFG3pic && dtpointers(s.Sdt))
            s.Sseg = CDATAREL;
        else
            s.Sseg = CDATA;
    }
    else
    {
        s.Sseg = CDATA;
    }
}

/*************************************
 * Write out a readonly string literal to the object file in an implementation-defined
 * manner. Create a Symbol to refer to it.
 * Params:
 *      str = pointer to string data (need not have terminating 0)
 *      len = number of characters in string
 *      sz = size of each character (1, 2 or 4)
 * Returns: a Symbol referring to it.
 */
@trusted public
Symbol* out_string_literal(const(char)* str, uint len, uint sz)
{
    tym_t ty = TYchar;
    if (sz == 2)
        ty = TYchar16;
    else if (sz == 4)
        ty = TYdchar;
    else if (sz == 8)
        ty = TYulong;

    Symbol* s = symbol_generate(SC.static_,type_static_array(len, tstypes[ty]));
    switch (config.objfmt)
    {
        case OBJ_ELF:
        case OBJ_MACH:
            s.Sseg = objmod.string_literal_segment(sz);
            break;

        case OBJ_MSCOFF: // goes into COMDATs, handled elsewhere
        default:
            assert(0);
    }

    /* If there are any embedded zeros, this can't go in the special string segments
     * which assume that 0 is the end of the string.
     */
    switch (sz)
    {
        case 1:
            if (memchr(str, 0, len))
                s.Sseg = CDATA;
            break;

        case 2:
            foreach (i; 0 .. len)
            {
                auto p = cast(const(ushort)*)str;
                if (p[i] == 0)
                {
                    s.Sseg = CDATA;
                    break;
                }
            }
            break;

        case 4:
            foreach (i; 0 .. len)
            {
                auto p = cast(const(uint)*)str;
                if (p[i] == 0)
                {
                    s.Sseg = CDATA;
                    break;
                }
            }
            break;

        case 8:
            foreach (i; 0.. len)
            {
                auto p = cast(const(ulong)*)str;
                if (p[i] == 0)
                {
                    s.Sseg = CDATA;
                    break;
                }
            }
            break;

        default:
            assert(0);
    }

    auto dtb = DtBuilder(0);
    dtb.nbytes(str[0 .. len * sz]);
    dtb.nzeros(cast(uint)sz);       // include terminating 0
    s.Sdt = dtb.finish();
    s.Sfl = FL.data;
    s.Salignment = sz;
    outdata(s);
    return s;
}


/******************************
 * Walk expression tree, converting it from a PARSER tree to
 * a code generator tree.
 * Params:
 *      e = expression tree
 *      addressOfParam = set to true if the address of a parameter is taken (I16 only)
 */

/// set by outelem() when it sees a nested function, which only the tree inliner expands
private __gshared bool outelemNestedFunc;

@trusted private
void outelem(elem* e, ref bool addressOfParam)
{
again:          // for tail recursion
    assert(e);
    elem_debug(e);

    debug if (OTbinary(e.Eoper))
        assert(e.E1 && e.E2);

    switch (e.Eoper)
    {
    default:
        //if (!EOP(e)) printf("e.Eoper = x%x\n",e.Eoper);
        if (OTbinary(e.Eoper))
        {   outelem(e.E1, addressOfParam);
            e = e.E2;
        }
        else if (OTunary(e.Eoper))
        {
            e = e.E1;
        }
        else
            break;
        goto again;                     /* iterate instead of recurse   */

    case OPaddr:
        elem* e1 = e.E1;
        if (e1.Eoper == OPvar)
        {   // Fold into an OPrelconst
            const tym = e.Ety;
            el_copy(e,e1);
            e.Ety = tym;
            e.Eoper = OPrelconst;
            el_free(e1);
            goto again;
        }
        goto default;

    case OPrelconst:
    case OPvar:
        Symbol* s = e.Vsym;
        assert(s);
        symbol_debug(s);
        switch (s.Sclass)
        {
            case SC.regpar:
            case SC.parameter:
            case SC.shadowreg:
                if (e.Eoper == OPrelconst)
                {
                    if (I16)
                        addressOfParam = true;   // taking addr of param list
                    else
                        s.Sflags &= ~(SFLdistinct | GTregcand);
                }
                break;

            case SC.static_:
            case SC.locstat:
            case SC.extern_:
            case SC.global:
            case SC.comdat:
            case SC.comdef:
            case SC.pseudo:
            case SC.inline:
            case SC.sinline:
            case SC.einline:
                if (s.Sfunc && (s.Sfunc.Fflags & Fnested) && tyfunc(s.ty()))
                    outelemNestedFunc = true;   // a call the tree inliner may take
                s.Sflags |= SFLlivexit;
                goto case;
            case SC.auto_:
            case SC.register:
            case SC.fastpar:
            case SC.bprel:
                if (e.Eoper == OPrelconst)
                {
                    s.Sflags &= ~(SFLdistinct | GTregcand);
                }
                else if (s.ty() & mTYfar)
                    e.Ety |= mTYfar;
                break;
            default:
                break;
        }
        break;

    case OPstring:
    case OPconst:
    case OPstrthis:
        break;

    case OPsizeof:
        assert(0);
    }
}

/*************************************
 * Go through symbol table and mark symbols that should
 * not be register candidates.
 * Params:
 *      psymtab = symbol table
 */

@trusted public
void out_regcand(Symbol*[] psymtab)
{
    //printf("out_regcand()\n");
    bool addressOfParam = false;                  // haven't taken addr of param yet

    void walk(elem* e)
    {
        while (1)
        {   elem_debug(e);

            if (OTbinary(e.Eoper))
            {   if (e.Eoper == OPstreq)
                {   if (e.E1.Eoper == OPvar)
                    {
                        Symbol* s = e.E1.Vsym;
                        s.Sflags &= ~(SFLdistinct | GTregcand);
                    }
                    if (e.E2.Eoper == OPvar)
                    {
                        Symbol* s = e.E2.Vsym;
                        s.Sflags &= ~(SFLdistinct | GTregcand);
                    }
                }
                walk(e.E1);
                e = e.E2;
            }
            else if (OTunary(e.Eoper))
            {
                // Don't put 'this' pointers in registers if we need
                // them for EH stack cleanup.
                if (e.Eoper == OPctor)
                {   elem* e1 = e.E1;

                    if (e1.Eoper == OPadd)
                        e1 = e1.E1;
                    if (e1.Eoper == OPvar)
                        e1.Vsym.Sflags &= ~GTregcand;
                }
                e = e.E1;
            }
            else
            {   if (e.Eoper == OPrelconst)
                {
                    Symbol* s = e.Vsym;
                    assert(s);
                    symbol_debug(s);
                    switch (s.Sclass)
                    {
                        case SC.regpar:
                        case SC.parameter:
                        case SC.shadowreg:
                            if (I16)
                                addressOfParam = true;       // taking addr of param list
                            else
                                s.Sflags &= ~(SFLdistinct | GTregcand);
                            break;

                        case SC.auto_:
                        case SC.register:
                        case SC.fastpar:
                        case SC.bprel:
                            s.Sflags &= ~(SFLdistinct | GTregcand);
                            break;

                        default:
                            break;
                    }
                }
                else if (e.Eoper == OPvar)
                {
                    if (e.Voffset)
                    {   if (!(e.Voffset == 1 && tybyte(e.Ety)) &&
                            !(e.Voffset == REGSIZE && tysize(e.Ety) == REGSIZE))
                        {
                            e.Vsym.Sflags &= ~GTregcand;
                        }
                    }
                }
                break;
            }
        }
    }

    const bool ifunc = (tybasic(funcsym_p.ty()) == TYifunc); // if interrupt handler function
    foreach (SYMIDX si, s; psymtab)
    {
        symbol_debug(s);
        //assert(sytab[s.Sclass] & SCSS);      // only stack variables
        s.Ssymnum = si;                        // Ssymnum trashed by cpp_inlineexpand
        if (!(s.ty() & (mTYvolatile | mTYshared)) &&
            !(ifunc && (s.Sclass == SC.parameter || s.Sclass == SC.regpar)) &&
            s.Sclass != SC.static_)
            s.Sflags |= (GTregcand | SFLdistinct);      // assume register candidate
        else
            s.Sflags &= ~(GTregcand | SFLdistinct);
    }

    for (block* b = bo.startblock; b; b = b.Bnext)
    {
        if (b.Belem)
            walk(b.Belem);

        // Any assembler blocks make everything ambiguous
        if (b.bc == BC.asm_)
            foreach (s; psymtab)
                s.Sflags &= ~(SFLdistinct | GTregcand);
    }

    // If we took the address of one parameter, assume we took the
    // address of all non-register parameters.
    if (addressOfParam)                      // if took address of a parameter
    {
        foreach (s; psymtab)
            if (s.Sclass == SC.parameter || s.Sclass == SC.shadowreg)
                s.Sflags &= ~(SFLdistinct | GTregcand);
    }
}


/**************************
 * Optimize function,
 * generate code for it,
 * and write it out.
 */

@trusted public
void writefunc(Symbol* sfunc)
{
    cstate.CSpsymtab = &globsym;
    writefunc2(sfunc, go, bo);
    cstate.CSpsymtab = null;
}

/// Functions with more elem nodes than this are not globally optimized.
enum maxOptimizedElems = 16_000;

/// Returns: whether the block list holds more than `limit` elem nodes.
@trusted
bool exceedsElemCount(const(block)* startblock, size_t limit)
{
    size_t n;

    void count(const(elem)* e)
    {
        while (e)
        {
            ++n;
            if (OTbinary(e.Eoper))
            {
                count(e.E2);
                e = e.E1;
            }
            else if (OTunary(e.Eoper))
                e = e.E1;
            else
                break;
        }
    }

    for (const(block)* b = startblock; b; b = b.Bnext)
    {
        count(b.Belem);
        if (n > limit)
            return true;
    }
    return false;
}


// --- temporary IR dump for the backend kernel prototype (DMD_IRDUMP=file) ---
import core.stdc.stdio : FILE, fopen, fwrite, fclose;
__gshared FILE* irdumpFile; __gshared int irdumpOn = -1;
__gshared uint[void*] irdumpGlob;
@trusted void irW(T)(T v) nothrow { fwrite(&v, T.sizeof, 1, irdumpFile); }
@trusted void irStr(const(char)* p) nothrow { import core.stdc.string : strlen; ushort n = cast(ushort)strlen(p); irW(n); fwrite(p, 1, n, irdumpFile); }
@trusted void irElem(elem* e) nothrow
{
    const op = e.Eoper;
    irW!ubyte(op);
    const tyb = tybasic(e.Ety);
    irW!ubyte(cast(ubyte)tyb);
    uint sz = (tyb == TYstruct || tyb == TYarray) ? (e.ET ? cast(uint)type_size(e.ET) : 0) : cast(uint)(tysize(tyb) < 0 ? 0 : tysize(tyb));
    ubyte fl = (tyfloating(tyb) ? 1 : 0) | (tyuns(tyb) ? 2 : 0) | (tyvector(tyb) ? 4 : 0);
    irW!ubyte(fl);
    irW!uint(sz);
    if (op == OPvar || op == OPrelconst)
    {
        Symbol* sy = e.Vsym;
        int idx;
        if (sy.Ssymnum != SYMIDX.max && sy.Ssymnum < globsym.length && globsym[sy.Ssymnum] is sy)
            idx = cast(int)sy.Ssymnum;
        else
        {
            auto pp = cast(void*)sy in irdumpGlob;
            if (pp) idx = -cast(int)(*pp) - 1;
            else
            {
                uint id;
                try { id = cast(uint)irdumpGlob.length; irdumpGlob[cast(void*)sy] = id; } catch (Exception) {}
                idx = int.min + cast(int)id;     // first appearance: name follows
            }
        }
        irW!int(idx);
        irW!long(cast(long)e.Voffset);
        if (idx < -0x4000_0000)
        {
            irStr(sy.Sident.ptr);
            irW!ubyte(tyfunc(sy.ty()) ? 1 : 0);
        }
    }
    else if (op == OPconst)
    {
        ulong[2] v = 0;
        import core.stdc.string : memcpy;
        memcpy(v.ptr, &e.EV, sz <= 16 ? sz : 16);
        irW!ulong(v[0]); irW!ulong(v[1]);
    }
    else if (OTbinary(op)) { irElem(e.E1); irElem(e.E2); }
    else if (OTunary(op)) irElem(e.E1);
}
@trusted void irDumpFunc(Symbol* sfunc, block* startblock) nothrow
{
    import core.stdc.stdlib : getenv;
    if (irdumpOn < 0)
    {
        auto p = getenv("DMD_IRDUMP");
        irdumpOn = p !is null;
        if (!irdumpOn) return;
        irdumpFile = fopen(p, "wb");
        irW!uint(0x4B524449);
        irW!uint(OPMAX);
        foreach (op; 0 .. OPMAX)
        {
            irW!ubyte(cast(ubyte)debtab[op].length); fwrite(debtab[op].ptr, 1, debtab[op].length, irdumpFile);
            irW!ubyte(OTbinary(op) ? 2 : OTunary(op) ? 1 : 0);
            irW!ubyte(OTrtol(op) ? 1 : 0);
        }
        import core.stdc.stdlib : atexit;
        atexit(&irDumpClose);
    }
    if (!irdumpOn) return;
    irW!uint(0x434E5546);
    irStr(sfunc.Sident.ptr);
    irW!ubyte(cast(ubyte)tybasic(sfunc.Stype.Tnext.Tty));
    irW!uint(cast(uint)globsym.length);
    foreach (sy; globsym[])
    {
        irW!ubyte(cast(ubyte)sy.Sclass);
        const tyb = tybasic(sy.ty());
        irW!ubyte(cast(ubyte)tyb);
        irW!ubyte((tyfloating(tyb) ? 1 : 0) | (tyuns(tyb) ? 2 : 0) | (tyvector(tyb) ? 4 : 0) | ((sy.Sflags & GTregcand) ? 8 : 0) | ((tyb == TYstruct || tyb == TYarray) ? 16 : 0));
        irW!uint(cast(uint)type_size(sy.Stype));
    }
    uint nb = 0;
    for (block* b = startblock; b; b = b.Bnext) b.Bweight = nb++;    // Bweight is recomputed by the optimizer
    irW!uint(nb);
    for (block* b = startblock; b; b = b.Bnext)
    {
        irW!ubyte(cast(ubyte)b.bc);
        irW!uint(cast(uint)b.Bsucc.length);
        foreach (sb; b.Bsucc[]) irW!uint(cast(uint)sb.Bweight);
        if (b.bc == BC.switch_)
        {
            irW!uint(cast(uint)b.Bswitch.length);
            foreach (v; b.Bswitch) irW!long(v);
        }
        irW!ubyte(b.Belem ? 1 : 0);
        if (b.Belem) irElem(b.Belem);
    }
}
extern (C) @trusted void irDumpClose() nothrow { if (irdumpFile) fclose(irdumpFile); }

// --- temporary backend statistics (DMD_BSTAT=1) ---
struct BStat { ulong tPre, tOpt, tCg, tPost, nFunc, nElemPre, nElemPost, nBlkPre, nBlkPost, nBytes, nOptFunc, nSaved, nSavedElem, nSavedBlk; ulong[8] hist; }
__gshared BStat bstat; __gshared int bstatOn = -1;
@trusted ulong bstatCountElems(const(elem)* e) nothrow
{
    ulong n = 0;
    while (e) { n++; if (OTleaf(e.Eoper)) break; if (OTbinary(e.Eoper)) n += bstatCountElems(e.E2); e = e.E1; }
    return n;
}
@trusted void bstatCount(block* b, ref ulong ne, ref ulong nb) nothrow
{
    for (; b; b = b.Bnext) { nb++; if (b.Belem) ne += bstatCountElems(b.Belem); }
}
@trusted extern (C) void bstatDump() nothrow
{
    import core.stdc.stdio;
    with (bstat) fprintf(stderr, "BSTAT kept for inlining: %llu functions, %llu elems, %llu blocks; sizes block %d elem %d Symbol %d\n", nSaved, nSavedElem, nSavedBlk, cast(int)block.sizeof, cast(int)elem.sizeof, cast(int)Symbol.sizeof);
    with (bstat) fprintf(stderr, "BSTAT funcs %llu optfuncs %llu elemsPre %llu elemsPost %llu blkPre %llu blkPost %llu bytes %llu  cyc: pre %llu opt %llu cg %llu post %llu\n",
        nFunc, nOptFunc, nElemPre, nElemPost, nBlkPre, nBlkPost, nBytes, tPre, tOpt, tCg, tPost);
}
@trusted ulong bstatTsc() nothrow { import core.time : MonoTime; return MonoTime.currTime.ticks; }

@trusted private
void writefunc2(Symbol* sfunc, ref GlobalOptimizer go, ref BlockOpt bo)
{
    if (bstatOn < 0)
    {
        import core.stdc.stdlib : getenv, atexit;
        bstatOn = getenv("DMD_BSTAT") !is null;
        if (bstatOn) atexit(&bstatDump);
    }
    ulong t0 = bstatOn ? bstatTsc() : 0;
    ulong t1, t2, t3;
    scope (exit) if (bstatOn) { const t4 = bstatTsc(); bstat.tPre += t1 - t0; bstat.tOpt += t2 - t1; bstat.tCg += t3 - t2; bstat.tPost += t4 - t3; bstat.nFunc++; }
    func_t* f = sfunc.Sfunc;

    debugb && printf("=========== writefunc %s ==================\n",sfunc.Sident.ptr);
    //symbol_print(sfunc);
    debug debugy && printf("writefunc(%s)\n",sfunc.Sident.ptr);

    /* Signify that function has been output                    */
    /* (before inline_do() to prevent infinite recursion!)      */
    f.Fflags &= ~Fpending;
    f.Fflags |= Foutput;

    if (eecontext.EEcompile && eecontext.EEfunc != sfunc)
        return;

    /* Copy local symbol table onto main one, making sure       */
    /* that the symbol numbers are adjusted accordingly */
    //printf("f.Flocsym.length = %d\n",f.Flocsym.length);
    debug debugy && printf("appending symbols to symtab...\n");
    const nsymbols = f.Flocsym.length;
    globsym.setLength(nsymbols);
    foreach (si; 0 .. nsymbols)
        globsym[si] = f.Flocsym[si];

    assert(bo.startblock == null);
    bo.startblock = sfunc.Sfunc.Fstartblock;
    sfunc.Sfunc.Fstartblock = null;
    assert(bo.startblock);

    assert(funcsym_p == null);
    funcsym_p = sfunc;
    tym_t tyf = tybasic(sfunc.ty());

    // TX86 computes parameter offsets in stackoffsets()
    //printf("globsym.length = %d\n", globsym.length);

    foreach (si, s; globsym[])
    {
        symbol_debug(s);
        //printf("symbol %d '%s'\n",si,s.Sident.ptr);

        type_size(s.Stype);    // do any forward template instantiations

        s.Ssymnum = si;        // Ssymnum trashed by cpp_inlineexpand
        s.Sflags &= ~(SFLdistinct | GTregcand);
        switch (s.Sclass)
        {
            case SC.bprel:
                s.Sfl = FL.bprel;
                goto L3;

            case SC.auto_:
            case SC.register:
                s.Sfl = FL.auto_;
                goto L3;

            case SC.fastpar:
                s.Sfl = FL.fast;
                goto L3;

            case SC.regpar:
            case SC.parameter:
            case SC.shadowreg:
                s.Sfl = FL.para;
                if (tyf == TYifunc)
                {   s.Sflags |= SFLlivexit;
                    break;
                }
            L3:
                if (!(s.ty() & (mTYvolatile | mTYshared)))
                    s.Sflags |= GTregcand | SFLdistinct; // assume register candidate   */
                break;

            case SC.pseudo:
                s.Sfl = FL.pseudo;
                break;

            case SC.static_:
                break;                  // already taken care of by datadef()

            case SC.stack:
                s.Sfl = FL.stack;
                break;

            default:
                symbol_print(*s);
                assert(0);
        }
    }

    bool addressOfParam = false;  // see if any parameters get their address taken
    bool anyasm = false;
    outelemNestedFunc = false;
    for (block* b = bo.startblock; b; b = b.Bnext)
    {
        memset(&b._BLU,0,block.sizeof - block._BLU.offsetof);
        if (b.Belem)
        {   outelem(b.Belem, addressOfParam);
            if (b.Belem.Eoper == OPhalt)
            {   b.bc = BC.exit;
                b.Bsucc.reset();
            }
        }
        if (b.bc == BC.asm_)
            anyasm = true;
        if (sfunc.Sflags & SFLexit && (b.bc == BC.ret || b.bc == BC.retexp))
        {   b.bc = BC.exit;
            b.Bsucc.reset();
        }
        assert(b != b.Bnext);
    }
    if (eecontext.EEelem)
    {
        const marksi = globsym.length;
        eecontext.EEin++;
        outelem(eecontext.EEelem, addressOfParam);
        eecontext.EEelem = doptelem(eecontext.EEelem, Goal.value);
        eecontext.EEin--;
        eecontext_convs(marksi);
    }

    // If we took the address of one parameter, assume we took the
    // address of all non-register parameters.
    if (addressOfParam | anyasm)        // if took address of a parameter
    {
        foreach (s; globsym[])
            if (anyasm || s.Sclass == SC.parameter)
                s.Sflags &= ~(SFLdistinct | GTregcand);
    }

    /* Unreachable blocks go before the kernel too: it does not take some kinds of
     * block, and a function it leaves to the code generator must have had them
     * removed before the trees were canonicalized for the kernel. A function the
     * kernel built directly from the typed tree has no blocks here.
     */
    import dmd.backend.kern.lower : kernEnabled, kernBuild, kernLean;
    const tooBig = go.mfoptim && exceedsElemCount(bo.startblock, maxOptimizedElems);
    const lean = kernLean() && eecontext.EEcompile != 1 && !eecontext.EEelem &&
        kernEnabled(go.mfoptim != 0 && !tooBig);
    import dmd.backend.kern.lower : kernPrebuilt;
    if (!kernPrebuilt)                      // not lowered directly from the typed tree
    {
        block_pred(bo.startblock);              // compute predecessors to blocks
        block_compbcount(go, bo.startblock);    // eliminate unreachable blocks
    }

    debug { } else
    {
        if (debugb)
        {
            WRfunc("codegen", funcsym_p, bo.startblock);
        }
    }

    /* The global optimizer and register allocator take time superlinear in
     * the size of a function, so very large functions get only block
     * optimization
     */
    const mfoptimSave = go.mfoptim;
    const flags4Save = config.flags4;
    scope (exit)
    {
        go.mfoptim = mfoptimSave;
        config.flags4 = flags4Save;
    }
    if (tooBig)
    {
        go.mfoptim = 0;
        config.flags4 &= ~CFG4optimized;
    }

    if (irdumpOn) irDumpFunc(sfunc, bo.startblock);
    if (bstatOn) { bstatCount(bo.startblock, bstat.nElemPre, bstat.nBlkPre); t1 = bstatTsc(); }
    bool kern = false;
    {
        import dmd.backend.kern.lower : kernPrebuilt;
        if (kernPrebuilt)
            kern = kernBuild(sfunc, bo.startblock);     // lowered directly from the typed tree
        else if (eecontext.EEcompile != 1 && kernEnabled(go.mfoptim != 0))
        {
            import dmd.backend.blockopt : bc_goal;
            // canonicalize the trees
            import dmd.backend.kern.lower : kernNoDopt;
            if (!kernNoDopt())
            for (block* b = bo.startblock; b; b = b.Bnext)
                if (b.Belem)
                    b.Belem = doptelem(b.Belem, bc_goal(b.bc) | Goal.struct_);
            if (go.mfoptim)
            {
                // expand the calls of the functions compiled ahead for that, as optfunc() does
                import dmd.backend.go : forwardReadonlyCopies, unifySameNameGlobals, pairSinCos;
                const n = inlineCount;
                /* the kernel inlines most calls (its own inliner, on the optimized code); the tree
                 * inliner takes nested functions, see treeInlineMode()
                 */
                import dmd.backend.inliner : treeInlineMode;
                if (treeInlineMode() != 2 && (!lean || outelemNestedFunc))
                    scanForInlines(sfunc);
                forwardReadonlyCopies(bo);
                unifySameNameGlobals(bo);
                pairSinCos(bo);
                if (inlineCount != n)
                    for (block* b = bo.startblock; b; b = b.Bnext)
                        if (b.Belem)
                            b.Belem = doptelem(b.Belem, bc_goal(b.bc) | Goal.struct_);
            }
            kern = kernBuild(sfunc, bo.startblock);
        }
    }
    {
        import dmd.backend.kern.lower : kernPrebuilt;
        assert(!kernPrebuilt);      // the code built by the kernel directly is written
    }
    if (kern)
    {
    }
    else if (go.mfoptim)
    {
        OPTIMIZER = 1;
        optfunc(go, bo);                    /* optimize function            */
        OPTIMIZER = 0;
        bstat.nOptFunc++;
    }
    else
    {
        //printf("blockopt()\n");
        blockopt(go, bo, go.changes);       /* optimize                     */
        // a function too large for the global optimizer still gets what -O selects
        if (mfoptimSave)
        {
            import dmd.backend.go : pairSinCos;
            pairSinCos(bo);
        }
    }

    if (bstatOn) { bstatCount(bo.startblock, bstat.nElemPost, bstat.nBlkPost); t2 = bstatTsc(); }
    assert(funcsym_p == sfunc);
    const int CSEGSAVE_DEFAULT = int.max;        // some unlikely number
    int csegsave = CSEGSAVE_DEFAULT;
    if (eecontext.EEcompile != 1)
    {
        if (symbol_iscomdat2(sfunc))
        {
            csegsave = cseg;
            objmod.comdat(sfunc);
            cseg = sfunc.Sseg;
        }
        else if (config.flags & CFGsegs) // if user set switch for this
        {
            objmod.codeseg(&funcsym_p.Sident[0], 1);
                                        // generate new code segment
        }
        cod3_align(cseg);               // align start of function
        objmod.func_start(sfunc);
    }

    //printf("codgen()\n");
    if (kern)
    {
        import dmd.backend.kern.x64 : kernWrite;
        import dmd.backend.kern.a64 : a64Write;
        if (config.target_cpu == TARGET_AArch64) a64Write(sfunc); else kernWrite(sfunc);
    }
    else
    {
        import dmd.backend.dwarfdbginf : dwarfKernFrame;
        dwarfKernFrame = false;
        codgen(sfunc);                  // generate code
    }
    if (bstatOn) { t3 = bstatTsc(); bstat.nBytes += sfunc.Ssize; }
    //printf("after codgen for %s Coffset %x\n",sfunc.Sident.ptr,Offset(cseg));
    {
        import dmd.backend.arm.lir : lirUndoBlockChanges;
        lirUndoBlockChanges();      // what is kept of the blocks is as the optimizer left them
    }
    sfunc.Sfunc.Fstartblock = bo.startblock;
    bool saveForInlining = canInlineFunction(sfunc);
    if (saveForInlining)
    {
        if (bstatOn) { bstat.nSaved++; bstatCount(bo.startblock, bstat.nSavedElem, bstat.nSavedBlk); }
        bo.startblock = null;
    }
    else
    {
        sfunc.Sfunc.Fstartblock = null;
        blocklist_free(bo, &bo.startblock);
        // the backend kernel expands calls of it from its own form of the function
        if (kern && sfunc.Sfunc.Fkernbody)
            sfunc.Sfunc.Fflags |= Finline;
    }

    objmod.func_term(sfunc);
    if (eecontext.EEcompile == 1)
        goto Ldone;
    if (sfunc.Sclass == SC.global)
    {
        if (config.objfmt == OBJ_MSCOFF && !(config.flags4 & CFG4allcomdat))
        {
            assert(sfunc.Sseg == cseg);
            //printf("objmod.pubdef %s\n", sfunc.Sident.ptr);
            objmod.pubdef(sfunc.Sseg,sfunc,sfunc.Soffset);       // make a public definition
        }

        addStartupReference(sfunc);
    }

    if (config.wflags & WFexpdef &&
        sfunc.Sclass != SC.static_ &&
        sfunc.Sclass != SC.sinline &&
        !(sfunc.Sclass == SC.inline && !(config.flags2 & CFG2comdat)) &&
        sfunc.ty() & mTYexport)
        objmod.export_symbol(sfunc,cast(uint)cgstate.Para.offset);      // export function definition

    /* This is to make uplevel references to SCfastpar variables
     * from nested functions work.
     */
    foreach (s; globsym[])
    {
        switch (s.Sclass)
        {   case SC.fastpar:
                s.Sclass = SC.auto_;
                break;

            default:
                break;
        }
    }
    /* After codgen() and writing debug info for the locals,
     * readjust the offsets of all stack variables so they
     * are relative to the frame pointer.
     * Necessary for nested function access to lexically enclosing frames.
     */
     if (!kern)
        cod3_adjSymOffsets(cgstate);

    if (symbol_iscomdat2(sfunc))         // if generated a COMDAT
    {
        assert(csegsave != CSEGSAVE_DEFAULT);
        objmod.setcodeseg(csegsave);       // reset to real code seg
        if (config.objfmt == OBJ_MACH)
            assert(cseg == CODE);
    }

    /* Check if function is a constructor or destructor, by     */
    /* seeing if the function name starts with _STI or _STD     */
    {
        version (LittleEndian)
        {
            short* p = cast(short*) sfunc.Sident.ptr;
            if (p[0] == (('S' << 8) | '_') && (p[1] == (('I' << 8) | 'T') || p[1] == (('D' << 8) | 'T')))
                objmod.setModuleCtorDtor(sfunc, sfunc.Sident.ptr[3] == 'I');
        }
        else
        {
            char* p = sfunc.Sident.ptr;
            if (p[0] == '_' && p[1] == 'S' && p[2] == 'T' &&
                (p[3] == 'I' || p[3] == 'D'))
                objmod.setModuleCtorDtor(sfunc, sfunc.Sident.ptr[3] == 'I');
        }
    }

Ldone:
    funcsym_p = null;

    if (saveForInlining)
    {
        f.Flocsym.setLength(globsym.length);
        foreach (si, s; globsym[])
            f.Flocsym[si] = s;
    }
    else
    {
    }
    globsym.setLength(0);

    //printf("done with writefunc()\n");
    //dfo.dtor();       // save allocation for next time
}

/*************************
 * Append bytes to segment until it is aligned to `datasize`
 * Params:
 *      seg = segment to be aligned
 *      datasize = size in bytes of object to be aligned
 */

@trusted public
void alignOffset(int seg,targ_size_t datasize)
{
    targ_size_t alignbytes = _align(datasize,Offset(seg)) - Offset(seg);
    //printf("seg %d datasize = x%x, Offset(seg) = x%x, alignbytes = x%x\n",
      //seg,datasize,Offset(seg),alignbytes);
    if (alignbytes)
        objmod.lidata(seg,Offset(seg),alignbytes);
}

/***************************************
 * Write data into read-only data segment.
 * Return symbol for it.
 */

enum ROMAX = 32;
struct Readonly
{
    Symbol* sym;
    size_t length;
    ubyte[ROMAX] p;
}

enum RMAX = 16;
private __gshared
{
    Readonly[RMAX] readonly;
    size_t readonly_length;
    size_t readonly_i;
}

@trusted public
void out_reset()
{
    readonly_length = 0;
    readonly_i = 0;
}

@trusted public
Symbol* out_readonly_sym(tym_t ty, void[] data)
{
    static if (0)
    {
        printf("out_readonly_sym(ty = x%x)\n", ty);
        foreach (i; 0 .. data.length)
            printf(" [%d] = %02x\n", i, (cast(ubyte*)data.ptr)[i]);
    }

    // Look for previous symbol we can reuse
    foreach (r; readonly[0 .. readonly_length])
    {
        if (r.length == data.length && memcmp(data.ptr, r.p.ptr, data.length) == 0)
            return r.sym;
    }

    Symbol* s;

    bool cdata = config.objfmt == OBJ_ELF ||
                 config.objfmt == OBJ_MSCOFF;
    if (cdata)
    {
        /* MACHOBJ can't go here, because the const data segment goes into
         * the _TEXT segment, and one cannot have a fixup from _TEXT to _TEXT.
         */
        s = objmod.sym_cdata(ty, data);
    }
    else
    {
        uint sz = tysize(ty);

        alignOffset(DATA, sz);
        s = symboldata(Offset(DATA),ty | mTYconst);
        s.Sseg = DATA;
        objmod.write_bytes(SegData[DATA], data);
        if (config.target_cpu == TARGET_AArch64)
            objmod.pubdef(DATA, s, s.Soffset);  // AArch64 relocations refer to a symbol, not a section
        //printf("s.Sseg = %d:x%x\n", s.Sseg, s.Soffset);
    }

    if (data.length <= ROMAX)
    {   Readonly* r;

        if (readonly_length < RMAX)
        {
            r = &readonly[readonly_length];
            readonly_length++;
        }
        else
        {   r = &readonly[readonly_i];
            readonly_i++;
            if (readonly_i >= RMAX)
                readonly_i = 0;
        }
        r.length = data.length;
        r.sym = s;
        memcpy(r.p.ptr, data.ptr, data.length);
    }
    return s;
}

/*************************************
 * Output Symbol `s` as a readonly comdat.
 * Params:
 *      s = comdat symbol
 *      data = array of data to write
 *      nzeros = number of trailing zeros to append
 */
@trusted public
void out_readonly_comdat(Symbol* s, const(void)[] data, uint nzeros)
{
    objmod.readonly_comdat(s);         // create comdat segment
    objmod.write_bytes(SegData[s.Sseg], data);
    objmod.lidata(s.Sseg, data.length, nzeros);
}

@trusted public
void Srcpos_print(ref const Srcpos srcpos, const(char)* func)
{
    printf("%s(", func);
    printf("Sfilename = %s", srcpos.Sfilename ? srcpos.Sfilename : "null".ptr);
    printf(", Slinnum = %u", srcpos.Slinnum);
    printf(")\n");
}

/*********************************************
 * If sfunc is the entry point, add a reference to pull
 * in the startup code.
 * Params:
 *      sfunc = function
 */
private
@trusted
void addStartupReference(Symbol* sfunc)
{
}
