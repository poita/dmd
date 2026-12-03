/**
 * Other global optimizations
 *
 * Copyright:   Copyright (C) 1986-1998 by Symantec
 *              Copyright (C) 2000-2026 by The D Language Foundation, All Rights Reserved
 * Authors:     $(LINK2 https://www.digitalmars.com, Walter Bright)
 * License:     Distributed under the Boost Software License, Version 1.0.
 *              https://www.boost.org/LICENSE_1_0.txt
 * Source:      https://github.com/dlang/dmd/blob/master/src/dmd/backend/gother.d
 * Coverage:    https://codecov.io/gh/dlang/dmd/src/master/src/dmd/backend/gother.d
 * Documentation: https://dlang.org/phobos/dmd_backend_gother.html
 */

module dmd.backend.gother;

import core.stdc.stdio;
import core.stdc.stdlib;

// qsort is only nothrow in newer versions of druntime (since 2.081.0)
private alias QsortCmp = extern(C) int function(scope const void*, scope const void*) nothrow;
private extern(C) void qsort(scope void* base, size_t nmemb, size_t size, QsortCmp compar) nothrow @nogc;
import core.stdc.time;

import dmd.backend.backconfig : debugc;
import dmd.backend.blockopt : BlockOpt, bo;
import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.oper;
import dmd.backend.global : size;
import dmd.backend.blockopt : block_clearvisit, block_visit, blockopt;
import dmd.backend.debugprint : WReqn;
import dmd.backend.dout : out_regcand;
import dmd.backend.evalu8 : iftrue;
import dmd.backend.gloop : dom;
import dmd.backend.go;
import dmd.backend.gflow : copiesOf, copyBlockOf, flowcpBit;
import dmd.backend.el;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;

import dmd.backend.barray;
import dmd.backend.dvec;

nothrow:
@safe:

@trusted
char symbol_isintab(const Symbol* s) { return sytab[s.Sclass] & SCSS; }


/**********************************************************************/

// Lists to help identify ranges of variables
private struct Elemdata
{
nothrow:
    elem* pelem;            // the elem in question
    block* pblock;          // which block it's in
    Barray!(elem*) rdlist;  // list of definition elems for* pelem

    /***************************
     * Reset memory so this allocation can be re-used.
     */
    void reset()
    {
        rdlist.reset();
    }

    /******************
     * Initialize instance at ed.
     */
    void emplace(elem* e,block* b)
    {
        this.pelem = e;
        this.pblock = b;
    }
}

private alias Elemdatas = Rarray!(Elemdata);

/********************************
 * Find `e` in Elemdata list.
 * Params:
 *      e = elem to find
 * Returns:
 *      Elemdata entry if found,
 *      null if not
 */
@trusted
private Elemdata* find(ref Elemdatas eds, elem* e)
{
    foreach (ref edl; eds)
    {
        if (edl.pelem == e)
            return &edl;
    }
    return null;
}

private struct EqRelInc
{
    /* These arrays ratchet up in size, and are recycled for each use rather
     * than being free'd and reallocated
     */
    Elemdatas eqeqlist;       // array of Elemdata's of OPeqeq & OPne elems
    Elemdatas rellist;        // array of Elemdata's of relop elems
    Elemdatas inclist;        // array of Elemdata's of increment elems

    void reset() nothrow
    {
        elemdatafree(eqeqlist);
        elemdatafree(rellist);
        elemdatafree(inclist);
    }

    /*****************
     * Free list of Elemdata's.
     */
    private static void elemdatafree(ref Elemdatas eds) nothrow
    {
        foreach (ref ed; eds)
            ed.reset();
        eds.reset();
    }
}

private __gshared
{
    EqRelInc eqrelinc;
}

/*************************** Constant Propagation ***************************/


/**************************
 * Constant propagation.
 * Also detects use of variable before any possible def.
 */

@trusted
public
void constprop(ref GlobalOptimizer go, ref BlockOpt bo, ref uint changes)
{
    rd_compute(go.defnod, bo, eqrelinc, changes);
    intranges(eqrelinc.rellist, eqrelinc.inclist, changes);        // compute integer ranges
    eqeqranges(eqrelinc.eqeqlist);       // see if we can eliminate some relationals

    eqrelinc.reset();           // reset for next time
}

/************************************
 * Compute reaching definitions.
 * Note: RD vectors are destroyed by this.
 */

@trusted
private void rd_compute(ref Barray!DefNode defnod, ref BlockOpt bo, ref EqRelInc eqrelinc, ref uint changes)
{
    if (debugc) printf("constprop()\n");
    assert(bo.dfo);
    flowrd(go, bo);           /* compute reaching definitions (rd)    */
    if (defnod.length == 0)   /* if no reaching defs                  */
        return;
    assert(eqrelinc.rellist.length == 0 && eqrelinc.inclist.length == 0 && eqrelinc.eqeqlist.length == 0);
    block_clearvisit(bo.startblock);
    foreach (b; bo.dfo[])    // for each block
    {
        switch (b.bc)
        {
            case BC.jcatch:
            case BC.finally_:
            case BC.lpad:
            case BC.asm_:
            case BC.catch_:
                block_visit(b);
                break;

            default:
                break;
        }
    }

    foreach (i, b; bo.dfo[])    // for each block
    {
        //printf("block %d Bin ",i); vec_println(b.Binrd);
        //printf("       Bout "); vec_println(b.Boutrd);

        if (b.Bflags & BFL.visited)
            continue;                   // not reliable for this block
        if (b.Belem)
        {
            constantPropagation(b, eqrelinc, changes);

            debug
            if (!(vec_equal(b.Binrd,b.Boutrd)))
            {
                int j;

                printf("block %d Binrd ", cast(int) i); vec_println(b.Binrd);
                printf("       Boutrd "); vec_println(b.Boutrd);
                WReqn(b.Belem);
                printf("\n");
                vec_xorass(b.Binrd,b.Boutrd);
                j = cast(int)vec_index(0,b.Binrd);
                WReqn(defnod[j].DNelem);
                printf("\n");
            }

            assert(vec_equal(b.Binrd,b.Boutrd));
        }
    }
}

/// The reaching definitions constantPropagation() lists for a variable
private __gshared Barray!(elem*) rdlBuffer;

/***************************
 * Constant propagation for block b
 *      Visit each elem in order
 *              If elem is a reference to a variable, and
 *              all the reaching defs of that variable are
 *              defining it to be a specific constant,
 *                      Replace reference with that constant.
 *              Generate warning if no reaching defs for a
 *              variable, and the variable is on the stack
 *              or in a register.
 *              If elem is an assignment or function call or OPasm
 *                      Modify vector of reaching defs.
 * Params:
 *      thisblock = block being constant propagated
 *      eqrelinc  = fill with data collected
 *      changes = incremented with changes
 */
@trusted
private void constantPropagation(block* thisblock, ref EqRelInc eqrelinc, ref uint changes)
{
    void conpropwalk(elem* n,vec_t IN)
    {
        vec_t L,R;
        elem* t;

        assert(n && IN);
        //printf("conpropwalk()\n"),elem_print(n);
        const op = n.Eoper;
        if (op == OPcolon || op == OPcolon2)
        {
            L = vec_clone(IN);
            switch (el_returns(n.E1) * 2 | el_returns(n.E2))
            {
                case 3: // E1 and E2 return
                    conpropwalk(n.E1,L);
                    conpropwalk(n.E2,IN);
                    vec_orass(IN,L);                // IN = L | R
                    break;

                case 2: // E1 returns
                    conpropwalk(n.E1,IN);
                    conpropwalk(n.E2,L);
                    break;

                case 1: // E2 returns
                    conpropwalk(n.E1,L);
                    conpropwalk(n.E2,IN);
                    break;

                case 0: // neither returns
                    conpropwalk(n.E1,L);
                    vec_copy(L,IN);
                    conpropwalk(n.E2,L);
                    break;

                default:
                    break;
            }
            vec_free(L);
        }
        else if (op == OPandand || op == OPoror)
        {
            conpropwalk(n.E1,IN);
            R = vec_clone(IN);
            conpropwalk(n.E2,R);
            if (el_returns(n.E2))
                vec_orass(IN,R);                // IN |= R
            vec_free(R);
        }
        else if (OTunary(op))
            goto L3;
        else if (ERTOL(n))
        {
            conpropwalk(n.E2,IN);
          L3:
            t = n.E1;
            if (OTassign(op))
            {
                if (t.Eoper == OPvar)
                {
                    // Note that the following ignores OPnegass
                    if (OTopeq(op) && sytab[t.Vsym.Sclass] & SCRD)
                    {
                        alias rdl = rdlBuffer;
                        rdl.setLength(0);
                        listrds(go, IN,t,null,&rdl);
                        if (!(config.flags & CFGnowarning)) // if warnings are enabled
                            chkrd(t,rdl);
                        if (auto e = chkprop(changes, t, rdl))
                        {   // Replace (t op= exp) with (t = e op exp)

                            e = el_copytree(e);
                            e.Ety = t.Ety;
                            n.E2 = el_bin(opeqtoop(op),n.Ety,e,n.E2);
                            n.Eoper = OPeq;
                        }
                    }
                }
                else
                    conpropwalk(t,IN);
            }
            else
                conpropwalk(t,IN);
        }
        else if (OTbinary(op))
        {
            if (OTassign(op))
            {   t = n.E1;
                if (t.Eoper != OPvar)
                    conpropwalk(t,IN);
            }
            else
                conpropwalk(n.E1,IN);
            conpropwalk(n.E2,IN);
        }

        // Collect data for subsequent optimizations
        if (OTbinary(op) && n.E1.Eoper == OPvar && n.E2.Eoper == OPconst)
        {
            switch (op)
            {
                case OPlt:
                case OPgt:
                case OPle:
                case OPge:
                    // Collect compare elems and their rd's in the rellist list
                    if (tyintegral(n.E1.Ety) &&
                        tyintegral(n.E2.Ety)
                       )
                    {
                        //printf("appending to rellist\n"); elem_print(n);
                        //printf("\trellist IN: "); vec_print(IN); printf("\n");
                        auto pdata = eqrelinc.rellist.push();
                        pdata.emplace(n, thisblock);
                        listrds(go, IN, n.E1, null, &pdata.rdlist);
                    }
                    break;

                case OPaddass:
                case OPminass:
                case OPpostinc:
                case OPpostdec:
                    // Collect increment elems and their rd's in the inclist list
                    if (tyintegral(n.E1.Ety))
                    {
                        //printf("appending to inclist\n"); elem_print(n);
                        //printf("\tinclist IN: "); vec_print(IN); printf("\n");
                        auto pdata = eqrelinc.inclist.push();
                        pdata.emplace(n, thisblock);
                        listrds(go, IN, n.E1, null, &pdata.rdlist);
                    }
                    break;

                case OPne:
                case OPeqeq:
                    // Collect compare elems and their rd's in the rellist list
                    if (tyintegral(n.E1.Ety) && !tyvector(n.Ety))
                    {   //printf("appending to eqeqlist\n"); elem_print(n);
                        auto pdata = eqrelinc.eqeqlist.push();
                        pdata.emplace(n, thisblock);
                        listrds(go, IN, n.E1, null, &pdata.rdlist);
                    }
                    break;

                default:
                    break;
            }
        }


        if (OTdef(op))                  /* if definition elem           */
            updaterd(go.defnod, n, IN, null);        /* then update IN vector        */

        /* now we get to the part that checks to see if we can  */
        /* propagate a constant.                                */
        if (op == OPvar && sytab[n.Vsym.Sclass] & SCRD)
        {
            //printf("const prop: %s\n", n.Vsym.Sident.ptr);
            alias rdl = rdlBuffer;
            rdl.setLength(0);
            listrds(go, IN,n,null,&rdl);

            if (!(config.flags & CFGnowarning))     // if warnings are enabled
                chkrd(n,rdl);
            elem* e = chkprop(changes, n, rdl);
            if (e)
            {
                tym_t nty = n.Ety;
                type* nt = n.ET;
                el_copy(n,e);
                n.Ety = nty;                       // retain original type
                n.ET = nt;
            }
        }
    }

    conpropwalk(thisblock.Belem, thisblock.Binrd);
}

/******************************
 * Give error if there are no reaching defs for variable v.
 */

@trusted
private void chkrd(elem* n, Barray!(elem*) rdlist)
{
    Symbol* sv;
    int unambig;

    sv = n.Vsym;
    assert(sytab[sv.Sclass] & SCRD);
    if (sv.Sflags & SFLnord)           // if already printed a warning
        return;
    if (sv.ty() & (mTYvolatile | mTYshared))
        return;
    unambig = sv.Sflags & SFLdistinct;
    foreach (d; rdlist)
    {
        elem_debug(d);
        if (d.Eoper == OPasm)          /* OPasm elems ruin everything  */
            return;
        if (OTassign(d.Eoper))
        {
            if (d.E1.Eoper == OPvar)
            {
                if (d.E1.Vsym == sv)
                    return;
            }
            else if (!unambig)
                return;
        }
        else
        {
            if (!unambig)
                return;
        }
    }

    // If there are any asm blocks, don't print the message
    foreach (b; bo.dfo[])
        if (b.bc == BC.asm_)
            return;

    // If variable contains bit fields, don't print message (because if
    // bit field is the first set, then we get a spurious warning).
    // STL uses 0 sized structs to transmit type information, so
    // don't complain about them being used before set.
    if (type_struct(sv.Stype))
    {
        if (sv.Stype.Ttag.Sstruct.Sflags & (STRbitfields | STR0size))
            return;
    }

    static if (0)
    {
        // If variable is zero length static array, don't print message.
        // BUG: Suppress error even if variable is initialized with void.
        if (sv.Stype.Tty == TYarray && sv.Stype.Tdim == 0)
        {
            printf("sv.Sident = %s\n", sv.Sident);
            return;
        }
    }

    //version (MARS)
    version(none)
    {
        /* Watch out for:
            void test()
            {
                void[0] x;
                auto y = x;
            }
         */
        if (type_size(sv.Stype) != 0)
        {
            error(n.Esrcpos, "variable %s used before set", sv.Sident.ptr);
        }
    }

    sv.Sflags |= SFLnord;              // no redundant messages
    //elem_print(n);
}

/**********************************
 * Look through the vector of reaching defs (IN) to see
 * if all defs of n are of the same constant. If so, replace
 * n with that constant.
 * Bit fields are gross, so don't propagate anything with assignments
 * to a bit field.
 * Note the flaw in the reaching def vector. There is currently no way
 * to detect RDs from when the function is invoked, i.e. RDs for parameters,
 * statics and globals. This could be fixed by adding dummy defs for
 * them before startblock, but we just kludge it and don't propagate
 * stuff for them.
 * Params:
 *      changes = increment for each change to the tree
 *      n = OPvar elem
 *      rdlist = reaching definitions
 * Returns:
 *      null    do not propagate constant
 *      e       constant elem that we should replace n with
 */

@trusted
private elem* chkprop(ref uint changes, elem* n, Barray!(elem*) rdlist)
{
    elem* foundelem = null;
    int unambig;
    Symbol* sv;
    tym_t nty;
    uint nsize;
    targ_size_t noff;

    //printf("checkprop: "); WReqn(n); printf("\n");
    assert(n && n.Eoper == OPvar);
    elem_debug(n);
    sv = n.Vsym;
    assert(sytab[sv.Sclass] & SCRD);
    nty = n.Ety;
    if (!tyscalar(nty))
        goto noprop;
    nsize = cast(uint)size(nty);
    noff = n.Voffset;
    unambig = sv.Sflags & SFLdistinct;
    foreach (d; rdlist)
    {
        elem_debug(d);

        //printf("\trd: "); WReqn(d); printf("\n");
        if (d.Eoper == OPasm)          /* OPasm elems ruin everything  */
            goto noprop;

        // Runs afoul of Buzilla 4506
        /*if (OTassign(d.Eoper) && EBIN(d))*/      // if assignment elem

        if (OTassign(d.Eoper))      // if assignment elem
        {
            const elem* t = d.E1;

            if (t.Eoper == OPvar)
            {
                assert(t.Vsym == sv);

                if (d.Eoper == OPstreq ||
                    !tyscalar(t.Ety))
                    goto noprop;        // not worth bothering with these cases

                if (d.Eoper == OPnegass)
                    goto noprop;        // don't bother with this case, either

                /* Everything must match or we must skip this variable  */
                /* (in case of assigning to overlapping unions, etc.)   */
                if (t.Voffset != noff ||
                    /* If sizes match, we are ok        */
                    size(t.Ety) != nsize &&
                        !(d.E2.Eoper == OPconst && size(t.Ety) > nsize && !tyfloating(d.E2.Ety)))
                    goto noprop;
            }
            else
            {
                if (unambig)            /* unambiguous assignments only */
                    continue;
                goto noprop;
            }
            if (d.Eoper != OPeq)
                goto noprop;
        }
        else                            /* must be a call elem          */
        {
            if (unambig)
                continue;
            goto noprop;            /* could be affected            */
        }

        if (d.E2.Eoper == OPconst || d.E2.Eoper == OPrelconst)
        {
            if (foundelem)              /* already found one            */
            {                           /* then they must be the same   */
                if (!el_match(foundelem,d.E2))
                    goto noprop;
            }
            else                        /* else this is it              */
                foundelem = d.E2;
        }
        else
            goto noprop;
    }

    if (foundelem)                      /* if we got one                 */
    {                                   /* replace n with foundelem      */
        debug if (debugc)
        {
            printf("const prop (");
            WReqn(n);
            printf(" replaced by ");
            WReqn(foundelem);
            printf("), %p to %p\n",foundelem,n);
        }
        ++changes;
        return foundelem;
    }
noprop:
    return null;
}

/***********************************
 * Index of go.defnod[], built by buildDefIndex() each time go.defnod[] is filled in
 */
struct DefIndex
{
    /* The go.defnod[] indices of the assignments to variables, by variable:
     * for the variables in globsym[], those of globsym[k] are
     * localDefs[localStart[k] .. localStart[k + 1]], in increasing order; the
     * others are in otherDefs sorted by the variable's address, then by index
     */
    static struct SymDef
    {
        const(Symbol)* s;
        uint i;
    }
    Barray!uint localStart;
    Barray!SymDef localDefs;
    Barray!SymDef otherDefs;

    vec_t asmDefs;      // the OPasm definitions
    vec_t anyDefs;      // the OPasm definitions, assignments through pointers and other definitions
    vec_t varDefs;      // the assignments to variables, which those listed still are

    /// Returns: the go.defnod[] indices of the assignments to `s`, in order
    @trusted SymDef[] defsOf(const Symbol* s) nothrow
    {
        const k = s.Ssymnum;
        if (k < globsym.length && globsym[k] is s)
            return localDefs[localStart[k] .. localStart[k + 1]];
        size_t lo = 0, hi = otherDefs.length;
        while (lo < hi)
        {
            const mid = (lo + hi) / 2;
            if (otherDefs[mid].s < s)
                lo = mid + 1;
            else
                hi = mid;
        }
        size_t end = lo;
        while (end < otherDefs.length && otherDefs[end].s is s)
            ++end;
        return otherDefs[lo .. end];
    }
}

public __gshared DefIndex defIndex;

/***********************************
 * Build defIndex for go.defnod[].
 */
@trusted
public void buildDefIndex(ref GlobalOptimizer go)
{
    alias di = defIndex;
    const n = go.defnod.length;
    const nsyms = globsym.length;
    di.localStart.setLength(nsyms + 1);
    di.localStart[][] = 0;
    di.otherDefs.setLength(0);
    vec_free(di.asmDefs);
    vec_free(di.anyDefs);
    vec_free(di.varDefs);
    di.asmDefs = vec_calloc(n);
    di.anyDefs = vec_calloc(n);
    di.varDefs = vec_calloc(n);

    /* The globsym[] index of the variable assigned by go.defnod[i], or nsyms for
     * another variable
     */
    size_t localOf(const Symbol* s)
    {
        const k = s.Ssymnum;
        return k < nsyms && globsym[k] is s ? k : nsyms;
    }

    foreach (uint i; 0 .. cast(uint)n)
    {
        elem* d = go.defnod[i].DNelem;
        const op = d.Eoper;
        if (op == OPasm)
        {
            vec_setbit(i, di.asmDefs);
            vec_setbit(i, di.anyDefs);
        }
        else if (OTassign(op) && d.E1.Eoper == OPvar)
        {
            const k = localOf(d.E1.Vsym);
            if (k < nsyms)
                ++di.localStart[k + 1];
            else
                di.otherDefs.push(DefIndex.SymDef(d.E1.Vsym, i));
            vec_setbit(i, di.varDefs);
        }
        else
            vec_setbit(i, di.anyDefs);
    }
    foreach (k; 0 .. nsyms)
        di.localStart[k + 1] += di.localStart[k];
    di.localDefs.setLength(di.localStart[nsyms]);
    for (size_t i = 0; (i = vec_index(i, di.varDefs)) < n; ++i)
    {
        const s = go.defnod[i].DNelem.E1.Vsym;
        const k = localOf(s);
        if (k < nsyms)
            di.localDefs[di.localStart[k]++] = DefIndex.SymDef(s, cast(uint)i);
    }
    foreach_reverse (k; 0 .. nsyms)             // restore the starts the stores advanced
        di.localStart[k + 1] = di.localStart[k];
    di.localStart[0] = 0;

    extern (C) static int cmp(scope const void* a, scope const void* b) nothrow
    {
        auto x = cast(const DefIndex.SymDef*)a;
        auto y = cast(const DefIndex.SymDef*)b;
        if (x.s !is y.s)
            return x.s < y.s ? -1 : 1;
        return x.i < y.i ? -1 : x.i > y.i;
    }
    if (di.otherDefs.length > 1)
        qsort(di.otherDefs[].ptr, di.otherDefs.length, DefIndex.SymDef.sizeof, &cmp);
}

/***********************************
 * Update defIndex for definition elem n of go.defnod[], which has been changed
 * from an assignment to a variable into an elem that is not a definition of it.
 */
@trusted
public void defIndexChanged(ref GlobalOptimizer go, elem* n)
{
    foreach (uint j; 0 .. cast(uint)go.defnod.length)
    {
        if (go.defnod[j].DNelem == n && vec_testbit(j, defIndex.varDefs))
        {
            assert(!(OTassign(n.Eoper) && n.E1.Eoper == OPvar));
            vec_clearbit(j, defIndex.varDefs);
            vec_setbit(j, defIndex.anyDefs);
            if (n.Eoper == OPasm)
                vec_setbit(j, defIndex.asmDefs);
        }
    }
}

/***********************************
 * Find all the reaching defs of OPvar e.
 * Params:
 *      IN = vector of definition nodes
 *      e = OPvar
 *      f = if not null, set RD bits in it
 *      rdlist = if not null, append reaching defs to it
 */

/* Returns: the index of the first bit at or after i set in both a and b, or n if none
 */
@trusted
private size_t nextInBoth(size_t i, const vec_t a, const vec_t b, size_t n)
{
    enum bits = vec_base_t.sizeof * 8;
    if (i >= n)
        return n;
    size_t w = i / bits;
    const nw = (n + bits - 1) / bits;
    vec_base_t x = a[w] & b[w] & (~cast(vec_base_t)0 << (i % bits));
    while (!x)
    {
        if (++w == nw)
            return n;
        x = a[w] & b[w];
    }
    import core.bitop : bsf;
    const r = w * bits + bsf(x);
    return r < n ? r : n;
}

@trusted
public
void listrds(ref GlobalOptimizer go, vec_t IN, elem* e, vec_t f, Barray!(elem*)* rdlist)
{
    assert(IN);
    assert(e.Eoper == OPvar);
    Barray!(elem*) checkList;
    vec_t checkF;
    const check = checkDefIndex();
    if (check)
    {
        if (f)
        {
            checkF = vec_calloc(vec_numbits(f));
            listrdsAll(go, IN, e, checkF, null);
        }
        else
            listrdsAll(go, IN, e, null, &checkList);
    }
    const listStart = rdlist ? rdlist.length : 0;

    Symbol* s = e.Vsym;
    const ty = e.Ety;
    uint nsize;
    if (tyscalar(ty))
        nsize = cast(uint)size(ty);
    const noff = e.Voffset;
    const unambig = s.Sflags & SFLdistinct;
    if (f)
        vec_clear(f);

    /* The definitions that may define e: the assignments to s, the OPasms,
     * and unless s is distinct the others but assignments to other variables
     */
    auto defs = defIndex.defsOf(s);
    const vec_t mask = unambig ? defIndex.asmDefs : defIndex.anyDefs;
    size_t k = 0;               // next of defs[]
    size_t i = 0;               // next of mask & IN
    while (1)
    {
        i = nextInBoth(i, IN, mask, go.defnod.length);
        while (k < defs.length && !(vec_testbit(defs[k].i, IN) && vec_testbit(defs[k].i, defIndex.varDefs)))
            ++k;
        const fromMask = i < go.defnod.length;
        const fromDefs = k < defs.length;
        if (!fromMask && !fromDefs)
            break;
        size_t j;
        if (fromDefs && (!fromMask || defs[k].i < i))
        {
            j = defs[k++].i;
            elem* d = go.defnod[j].DNelem;
            elem* t = d.E1;
            if (d.Eoper != OPstreq && tyscalar(ty) && tyscalar(t.Ety))
            {
                // If t does not overlap e, then it doesn't affect things
                if (!(noff + nsize > t.Voffset && t.Voffset + size(t.Ety) > noff))
                    continue;
            }
        }
        else
            j = i++;
        if (f)
            vec_setbit(j, f);
        else
            (*rdlist).push(go.defnod[j].DNelem);
    }

    if (check)
    {
        bool same;
        if (f)
        {
            same = vec_equal(f, checkF) != 0;
            vec_free(checkF);
        }
        else
            same = (*rdlist)[listStart .. $] == checkList[];
        checkList.dtor();
        if (!same)
        {
            fprintf(stderr, "def index mismatch for %s in %s\n", s.Sident.ptr, funcsym_p ? funcsym_p.Sident.ptr : "?".ptr);
            abort();
        }
    }
}

/* Whether to check that listrds() finds what listrdsAll() does, set by the
 * environment variable DMD_CHECK_DEF_INDEX
 */
private __gshared int checkDefIndexState = -1;

@trusted
public bool checkDefIndex()
{
    if (checkDefIndexState < 0)
        checkDefIndexState = getenv("DMD_CHECK_DEF_INDEX") !is null;
    return checkDefIndexState != 0;
}

/* listrds() by looking at every reaching definition
 */
@trusted
private void listrdsAll(ref GlobalOptimizer go, vec_t IN, elem* e, vec_t f, Barray!(elem*)* rdlist)
{
    uint unambig;
    Symbol* s;
    uint nsize;
    targ_size_t noff;
    tym_t ty;

    //printf("listrds: "); WReqn(e); printf("\n");
    assert(IN);
    assert(e.Eoper == OPvar);
    s = e.Vsym;
    ty = e.Ety;
    if (tyscalar(ty))
        nsize = cast(uint)size(ty);
    noff = e.Voffset;
    unambig = s.Sflags & SFLdistinct;
    if (f)
        vec_clear(f);
    for (size_t i = 0; (i = vec_index(i, IN)) < go.defnod.length; ++i)
    {
        elem* d = go.defnod[i].DNelem;
        //printf("\tlooking at "); WReqn(d); printf("\n");
        const op = d.Eoper;
        if (op == OPasm)                // assume ASM elems define everything
            goto listit;
        if (OTassign(op))
        {   elem* t = d.E1;

            if (t.Eoper == OPvar && t.Vsym == s)
            {   if (op == OPstreq)
                    goto listit;
                if (!tyscalar(ty) || !tyscalar(t.Ety))
                    goto listit;
                // If t does not overlap e, then it doesn't affect things
                if (noff + nsize > t.Voffset &&
                    t.Voffset + size(t.Ety) > noff)
                    goto listit;                // it's an assignment to s
            }
            else if (t.Eoper != OPvar && !unambig)
                goto listit;            /* assignment through pointer   */
        }
        else if (!unambig)
            goto listit;                /* probably a function call     */
        continue;

    listit:
        //printf("\tlisting "); WReqn(d); printf("\n");
        if (f)
            vec_setbit(i,f);
        else
            (*rdlist).push(d);     // add the definition node
    }
}

/********************************************
 * Look at reaching defs for expressions of the form (v == c) and (v != c).
 * If all definitions of v are c or are not c, then we can replace the
 * expression with 1 or 0.
 * Params:
 *      eqeqlist = array of == and != expressions
 */

@trusted
private void eqeqranges(ref Elemdatas eqeqlist)
{
    Symbol* v;
    int sz;
    elem* e;
    targ_llong c;
    int result;

    foreach (ref rel; eqeqlist)
    {
        e = rel.pelem;
        v = e.E1.Vsym;
        if (!(sytab[v.Sclass] & SCRD))
            continue;
        sz = tysize(e.E1.Ety);
        c = el_tolong(e.E2);

        result = -1;                    // result not known yet
        foreach (erd; rel.rdlist)
        {
            elem* erd1;
            int szrd;
            int tmp;

            elem_debug(erd);
            if (erd.Eoper != OPeq ||
                (erd1 = erd.E1).Eoper != OPvar ||
                erd.E2.Eoper != OPconst
               )
                goto L1;
            szrd = tysize(erd1.Ety);
            if (erd1.Voffset + szrd <= e.E1.Voffset ||
                e.E1.Voffset + sz <= erd1.Voffset)
                continue;               // doesn't affect us, skip it
            if (szrd != sz || e.E1.Voffset != erd1.Voffset)
                goto L1;                // overlapping - forget it

            tmp = (c == el_tolong(erd.E2));
            if (result == -1)
                result = tmp;
            else if (result != tmp)
                goto L1;
        }
        if (result >= 0)
        {
            //printf("replacing with %d\n",result);
            el_free(e.E1);
            el_free(e.E2);
            e.Vint = (e.Eoper == OPeqeq) ? result : result ^ 1;
            e.Eoper = OPconst;
        }
    L1:
    }
}

/******************************
 * Examine rellist and inclist to determine if any of the signed compare
 * elems in rellist can be replace by unsigned compares.
 * Params:
 *      rellist = array of relationals in function
 *      inclist = array of increment elems in function
 *      changes = increment for any changes
 */

@trusted
private void intranges(ref Elemdatas rellist, ref Elemdatas inclist, ref uint changes)
{
    block* rb;
    block* ib;
    Symbol* v;
    elem* rdeq;
    elem* rdinc;
    uint incop,relatop;
    targ_llong initial,increment,final_;

    if (debugc) printf("intranges()\n");
    static if (0)
    {
        foreach (int i, ref rel; rellist)
        {
            printf("[%d] rel.pelem: ", i); WReqn(rel.pelem); printf("\n");
        }
    }

    foreach (ref rel; rellist)
    {
        rb = rel.pblock;
        //printf("rel.pelem: "); WReqn(rel.pelem); printf("\n");
        assert(rel.pelem.E1.Eoper == OPvar);
        v = rel.pelem.E1.Vsym;

        // RD info is only reliable for registers and autos
        if (!(sytab[v.Sclass] & SCRD))
            continue;

        /* Look for two rd's: an = and an increment     */
        if (rel.rdlist.length != 2)
            continue;
        rdeq = rel.rdlist[1];
        if (rdeq.Eoper != OPeq)
        {   rdinc = rdeq;
            rdeq = rel.rdlist[0];
            if (rdeq.Eoper != OPeq)
                continue;
        }
        else
            rdinc = rel.rdlist[0];

        static if (0)
        {
            printf("\neq:  "); WReqn(rdeq); printf("\n");
            printf("rel: "); WReqn(rel.pelem); printf("\n");
            printf("inc: "); WReqn(rdinc); printf("\n");
        }

        incop = rdinc.Eoper;
        if (!OTpost(incop) && incop != OPaddass && incop != OPminass)
            continue;

        /* lvalues should be unambiguous defs   */
        if (rdeq.E1.Eoper != OPvar || rdinc.E1.Eoper != OPvar)
            continue;
        /* rvalues should be constants          */
        if (rdeq.E2.Eoper != OPconst || rdinc.E2.Eoper != OPconst)
            continue;

        /* Ensure that the only defs reaching the increment elem (rdinc) */
        /* are rdeq and rdinc.                                          */
        foreach (ref iel; inclist)
        {
            elem* rd1;
            elem* rd2;

            ib = iel.pblock;
            if (iel.pelem != rdinc)
                continue;               /* not our increment elem       */
            if (iel.rdlist.length != 2)
            {
                //printf("!= 2\n");
                break;
            }
            rd1 = iel.rdlist[0];
            rd2 = iel.rdlist[1];
            /* The rd's for the relational elem (rdeq,rdinc) must be    */
            /* the same as the rd's for tne increment elem (rd1,rd2).   */
            if (rd1 == rdeq && rd2 == rdinc || rd1 == rdinc && rd2 == rdeq)
                goto found;
        }
        goto nextrel;

    found:
        // Check that all paths from rdinc to rdinc must pass through rdrel
        {
            int i;

            // ib:      block of increment
            // rb:      block of relational
            i = loopcheck(ib,ib,rb);
            block_clearvisit(bo.startblock);
            if (i)
                continue;
        }

        /* Gather initial, increment, and final values for loop */
        initial = el_tolong(rdeq.E2);
        increment = el_tolong(rdinc.E2);
        if (incop == OPpostdec || incop == OPminass)
            increment = -increment;
        relatop = rel.pelem.Eoper;
        final_ = el_tolong(rel.pelem.E2);
        //printf("initial = %d, increment = %d, final_ = %d\n",initial,increment,final_);

        /* Determine if we can make the relational an unsigned  */
        if (initial >= 0)
        {
            if (final_ == 0 && relatop == OPge)
            {
                /* if the relation is (i >= 0) there is likely some dependency
                 * on switching sign, so do not make it unsigned
                 */
            }
            else if (final_ >= initial)
            {
                /* With (i <= final_) or (i > final_) the variable reaches
                 * final_ + increment, which must not wrap around to a value
                 * the signed and the unsigned comparison order differently
                 */
                const sz = tysize(rel.pelem.E1.Ety);
                const targ_llong max = sz >= 8 ? targ_llong.max : (1L << (sz * 8 - 1)) - 1;
                const reachesNext = relatop == OPle || relatop == OPgt;
                if (increment > 0 && ((final_ - initial) % increment) == 0 &&
                    !(reachesNext && final_ > max - increment))
                    goto makeuns;
            }
            else if (final_ >= 0)
            {   /* 0 <= final_ < initial */
                if (increment < 0 && ((final_ - initial) % increment) == 0 &&
                    !(final_ + increment < 0 &&
                        (relatop == OPge || relatop == OPlt)
                     )
                   )
                {
                makeuns:
                    if (!tyuns(rel.pelem.E2.Ety))
                    {
                        rel.pelem.E2.Ety = touns(rel.pelem.E2.Ety);
                        rel.pelem.Nflags |= NFLtouns;

                        debug
                        if (debugc)
                        {   WReqn(rel.pelem);
                            printf(" made unsigned, initial = %lld, increment = %lld," ~
                                   " final_ = %lld\n",cast(long)initial,cast(long)increment,cast(long)final_);
                        }
                        ++changes;
                    }
                }
            }
        }

      nextrel:
    }
}

/******************************
 * Look for initialization and increment expressions in loop.
 * Very similar to intranges().
 * Params:
 *   rellist = list of relationals in function
 *   inclist = list of increment elems in function.
 *   erel = loop compare expression of the form (v < c)
 *   rdeq = set to loop initialization of v
 *   rdinc = set to loop increment of v
 * Returns:
 *   false if cannot find rdeq or rdinc
 */

@trusted
public bool findloopparameters(ref GlobalOptimizer go, elem* erel, ref elem* rdeq, ref elem* rdinc)
{
    if (debugc) printf("findloopparameters()\n");
    const bool log = false;

    bool returnResult(bool result)
    {
        eqrelinc.reset();
        return result;
    }

    assert(erel.E1.Eoper == OPvar);
    Symbol* v = erel.E1.Vsym;

    // RD info is only reliable for registers and autos
    if (!(sytab[v.Sclass] & SCRD))
        return false;

    rd_compute(go.defnod, bo, eqrelinc, go.changes);     // compute rellist, inclist, eqeqlist

    /* Find `erel` in `rellist`
     */
    Elemdata* rel = eqrelinc.rellist.find(erel);
    if (!rel)
    {
        if (log) printf("\trel not found\n");
        return returnResult(false);
    }

    block* rb = rel.pblock;
    //printf("rel.pelem: "); WReqn(rel.pelem); printf("\n");


    // Look for one reaching definition: an increment
    if (rel.rdlist.length != 1)
    {
        if (log) printf("\tnitems = %d\n", cast(int)rel.rdlist.length);
        return returnResult(false);
    }

    rdinc = rel.rdlist[0];

    static if (0)
    {
        printf("\neq:  "); WReqn(rdeq); printf("\n");
        printf("rel: "); WReqn(rel.pelem); printf("\n");
        printf("inc: "); WReqn(rdinc); printf("\n");
    }

    uint incop = rdinc.Eoper;
    if (!OTpost(incop) && incop != OPaddass && incop != OPminass)
    {
        if (log) printf("\tnot += or -=\n");
        return returnResult(false);
    }

    Elemdata* iel = eqrelinc.inclist.find(rdinc);
    if (!iel)
    {
        if (log) printf("\trdinc not found\n");
        return returnResult(false);
    }

    /* The increment should have two reaching definitions:
     *   the initialization
     *   the increment itself
     * We already have the increment (as rdinc), but need the initialization (rdeq)
     */
    if (iel.rdlist.length != 2)
    {
        if (log) printf("nitems != 2\n");
        return returnResult(false);
    }
    elem* rd1 = iel.rdlist[0];
    elem* rd2 = iel.rdlist[1];
    if (rd1 == rdinc)
        rdeq = rd2;
    else if (rd2 == rdinc)
        rdeq = rd1;
    else
    {
        if (log) printf("\tnot (rdeq,rdinc)\n");
        return returnResult(false);
    }

    // lvalues should be unambiguous defs
    if (rdeq.Eoper != OPeq || rdeq.E1.Eoper != OPvar || rdinc.E1.Eoper != OPvar)
    {
        if (log) printf("\tnot OPvar\n");
        return returnResult(false);
    }

    // rvalues should be constants
    if (rdeq.E2.Eoper != OPconst || rdinc.E2.Eoper != OPconst)
    {
        if (log) printf("\tnot OPconst\n");
        return returnResult(false);
    }

    /* Check that all paths from rdinc to rdinc must pass through rdrel
     * iel.pblock = block of increment
     * rel.pblock = block of relational
     */
    int i = loopcheck(iel.pblock,iel.pblock,rel.pblock);
    block_clearvisit(bo.startblock);
    if (i)
    {
        if (log) printf("\tnot loopcheck()\n");
        return returnResult(false);
    }

    return returnResult(true);
}

/***********************
 * Return true if there is a path from start to inc without
 * passing through rel.
 */

@trusted
private int loopcheck(block* start,block* inc,block* rel)
{
    if (!(start.Bflags & BFL.visited))
    {   start.Bflags |= BFL.visited;    /* guarantee eventual termination */

        foreach (b; start.Bsucc[])
        {
            if (b != rel && (b == inc || loopcheck(b,inc,rel)))
                return true;
        }
    }
    return false;
}

/****************************
 * Do copy propagation.
 * Copy propagation elems are of the form OPvar=OPvar, and they are
 * in go.expnod[].
 */


/* State of copyprop() between walks of the blocks
 */
private struct CopyProp
{
    Barray!vec_t ins;           // for each block in bo.dfo[], the copies reaching its start

    /* For each block in bo.dfo[], whether walking it again could change it: it has
     * not been walked through since a change to the copies reaching it, or the last
     * walk through it changed it
     */
    Barray!bool dirty;

    /* The copies whose rvalue a walk changed to symbol globsym[i], as lists through
     * extraNext[] starting at extraHead[i], which copiesOf() does not know about
     */
    Barray!uint extraHead;
    Barray!uint extraNext;
    Barray!uint extraCopy;

    /* Whether a walk turned an assignment of one variable to another into a copy,
     * which only rerunning flowcp() adds to go.expnod[]
     */
    bool newCopy;
}

private __gshared CopyProp cpState;

private enum uint noCopy = uint.max;

/* Whether to check the incremental copy propagation data flow against flowcp(),
 * set by the environment variable DMD_CHECK_CP_INCR
 */
private __gshared int checkCopyPropState = -1;

@trusted
private bool checkCopyProp()
{
    if (checkCopyPropState < 0)
        checkCopyPropState = getenv("DMD_CHECK_CP_INCR") !is null;
    return checkCopyPropState != 0;
}

/* Whether assignment n is one that flowcp() treats as a copy
 */
@trusted
package bool isCopy(const elem* n)
{
    if (n.Eoper != OPeq && n.Eoper != OPstreq)
        return false;
    const e1 = n.E1;
    const e2 = n.E2;
    return e1.Eoper == OPvar &&
           e2.Eoper == OPvar &&
           !((e1.Ety | e2.Ety) & (mTYvolatile | mTYshared)) &&
           (!config.fpxmmregs ||
            (!tyfloating(e1.Vsym.Stype.Tty) == !tyfloating(e2.Vsym.Stype.Tty))) &&
           e1.Vsym != e2.Vsym &&
           /* AArch64: a part of a larger variable is read from memory, so the
            * copy, which can be in a register, is not replaced by it
            */
           !(config.target_cpu == TARGET_AArch64 && n.Eoper == OPeq &&
             (e2.Voffset || tysize(e2.Ety) != type_size(e2.Vsym.Stype)));
}

/* Compute the copies reaching each block with flowcp() and start the walks over
 * Returns:
 *      false if there are no copies
 */
@trusted
private bool copyPropFlow(ref GlobalOptimizer go, ref BlockOpt bo)
{
    alias cs = cpState;
    flowcp(go, bo);           /* compute available copy statements    */
    assert(go.exptop == go.expnod.length);
    foreach (v; cs.ins[])
        vec_free(v);
    cs.ins.setLength(0);
    cs.extraHead.setLength(globsym.length);
    cs.extraHead[][] = noCopy;
    cs.extraNext.setLength(0);
    cs.extraCopy.setLength(0);
    cs.newCopy = false;
    if (go.exptop <= 1)
        return false;
    foreach (b; bo.dfo[])
        cs.ins.push(vec_clone(b.Bin));
    cs.dirty.setLength(bo.dfo.length);
    cs.dirty[][] = true;
    return true;
}

/* Update the data flow after a walk changed the rvalue of copy go.expnod[j]
 */
@trusted
private void copyPropUpdate(ref GlobalOptimizer go, ref BlockOpt bo, uint j)
{
    alias cs = cpState;
    elem* c = go.expnod[j];

    /* The walks change only where copy j can be available, and at the copy
     */
    cs.dirty[copyBlockOf(go, bo, j)] = true;
    foreach (i, v; cs.ins[])
    {
        if (vec_testbit(j, v))
            cs.dirty[i] = true;
    }

    if (!isCopy(c))
    {
        // flowcp() would no longer see it as a copy, so it never becomes available
        c.Eexp = 0;
        foreach (v; cs.ins[])
            vec_clearbit(j, v);
    }
    else
    {
        Symbol* s2 = c.E2.Vsym;
        if (Symbol_isAffected(*c.E1.Vsym) || Symbol_isAffected(*s2))
            vec_setbit(j, go.defkill);
        else
            vec_clearbit(j, go.defkill);
        const si = s2.Ssymnum;
        if (si < globsym.length && globsym[si] is s2)
        {
            cs.extraNext.push(cs.extraHead[si]);
            cs.extraCopy.push(j);
            cs.extraHead[si] = cast(uint)(cs.extraCopy.length - 1);
        }
        flowcpBit(go, bo, j, cs.ins[]);
        foreach (i, v; cs.ins[])
        {
            if (vec_testbit(j, v))
                cs.dirty[i] = true;
        }
    }

    if (checkCopyProp())
    {
        /* Rerun flowcp(), which renumbers the copies, and compare the copies
         * reaching each block by their elems
         */
        Barray!(elem*) before;
        foreach (e; go.expnod[])
            before.push(e);
        Barray!vec_t ins;
        foreach (v; cs.ins[])
            ins.push(vec_clone(v));
        if (!copyPropFlow(go, bo))
        {
            foreach (v; ins[])
                if (!vec_disjoint(v, v))
                    goto Lmismatch;
        }
        else
        {
            foreach (i, v; ins[])
            {
                foreach (k, e; before[])
                {
                    if (!k)
                        continue;
                    const was = vec_testbit(k, v) != 0;
                    const now = e.Eexp && go.expnod[e.Eexp] is e && vec_testbit(e.Eexp, cs.ins[i]);
                    if (was != now)
                        goto Lmismatch;
                }
            }
        }
        foreach (v; ins[])
            vec_free(v);
        ins.dtor();
        before.dtor();
        return;

    Lmismatch:
        fprintf(stderr, "copy propagation data flow mismatch in %s\n", funcsym_p ? funcsym_p.Sident.ptr : "?".ptr);
        abort();
    }
}

@trusted
public void copyprop(ref GlobalOptimizer go, ref BlockOpt bo)
{
    out_regcand(globsym[]);
    if (debugc) printf("copyprop()\n");
    assert(bo.dfo);

    alias cs = cpState;
    if (!copyPropFlow(go, bo))
        return;             // none available
    while (1)
    {
        uint recalc;
        foreach (i, b; bo.dfo[])    // for each block
        {
            if (b.Belem && cs.dirty[i])
            {
                vec_copy(b.Bin, cs.ins[i]);
                const changesBefore = go.changes;
                recalc = copyPropWalk(go, b.Belem, b.Bin, go.changes);
                /* b.Bin and b.Bout need not be equal here, as in:
                 *      a=b; d=a; a=b;
                 * The equations changed to:
                 *      a=b; d=b; a=b;
                 * and the d=b copy elem now reaches the end
                 * of the block (the d=a elem didn't).
                 */
                if (recalc)
                    break;
                cs.dirty[i] = go.changes != changesBefore;
            }
        }
        if (!recalc)
            break;
        if (cs.newCopy)
        {
            if (!copyPropFlow(go, bo))
                break;
        }
        else
        {
            copyPropUpdate(go, bo, recalc);
            if (!cs.ins.length)
                break;      // checking reran flowcp(), which found no copies
        }
    }
    foreach (v; cs.ins[])
        vec_free(v);
    cs.ins.setLength(0);
}

/*****************************
 * Walk tree n, doing copy propagation as we go.
 * Keep IN up to date.
 * Params:
 *      n = tree to walk & do copy propagation in
 *      IN = vector of live copy expressions, updated as progress is made
 * Returns:
 *      the go.expnod[] index of a copy whose rvalue was changed, after which the
 *      data flow equations need to be recalculated and the walk tried again;
 *      0 if none
 */

@trusted
private uint copyPropWalk(ref GlobalOptimizer go, elem* n, vec_t IN, ref uint changes)
{
    alias cs = cpState;
    uint recalc = 0;
    int nocp = 0;
    elem* rvalueOf = null;      // the copy whose rvalue is being walked

    /* Clear in IN the copies that definition of s kills, those with s as an operand
     */
    void killCopies(Symbol* s, vec_t IN)
    {
        void kill(uint i)
        {
            if (vec_testbit(i, IN))
            {
                elem* c = go.expnod[i];
                if (c.E1.Vsym == s || c.E2.Vsym == s)
                    vec_clearbit(i, IN);
            }
        }

        const(uint)[] list;
        if (!copiesOf(s, list))
        {
            for (size_t i = 0; (i = vec_index(i, IN)) < go.exptop; ++i)
                kill(cast(uint)i);
            return;
        }
        foreach (i; list)
            kill(i);
        for (uint k = cs.extraHead[s.Ssymnum]; k != noCopy; k = cs.extraNext[k])
            kill(cs.extraCopy[k]);
    }

    void cpwalk(elem* n, vec_t IN)
    {
        assert(n && IN);
        /*chkvecdim(go.exptop,0);*/
        if (recalc)
            return;

        elem* t;
        const op = n.Eoper;
        if (op == OPcolon || op == OPcolon2)
        {
            vec_t L = vec_clone(IN);
            cpwalk(n.E1,L);
            cpwalk(n.E2,IN);
            vec_andass(IN,L);               // IN = L & R
            vec_free(L);
        }
        else if (op == OPandand || op == OPoror)
        {
            cpwalk(n.E1,IN);
            vec_t L = vec_clone(IN);
            cpwalk(n.E2,L);
            vec_andass(IN,L);               // IN = L & R
            vec_free(L);
        }
        else if (OTunary(op))
        {
            t = n.E1;
            if (OTassign(op))
            {
                if (t.Eoper == OPind)
                    cpwalk(t.E1,IN);
            }
            else if (op == OPctor || op == OPdtor)
            {
                /* This kludge is necessary because in except_pop()
                 * an el_match is done on the lvalue. If copy propagation
                 * changes the OPctor but not the corresponding OPdtor,
                 * then the match won't happen and except_pop()
                 * will fail.
                 */
                nocp++;
                cpwalk(t,IN);
                nocp--;
            }
            else
                cpwalk(t,IN);
        }
        else if (OTassign(op))
        {
            if (n.E2.Eoper == OPvar && (op == OPeq || op == OPstreq) && n.E1.Eoper == OPvar)
            {
                Symbol* before = n.E2.Vsym;
                rvalueOf = n;
                cpwalk(n.E2,IN);
                rvalueOf = null;
                if (!n.Eexp && n.E2.Vsym != before && isCopy(n))
                    cs.newCopy = true;
            }
            else
                cpwalk(n.E2,IN);
            t = n.E1;
            if (t.Eoper == OPind)
                cpwalk(t,IN);
            else
            {
                debug if (t.Eoper != OPvar) elem_print(n);
                assert(t.Eoper == OPvar);
            }
        }
        else if (ERTOL(n))
        {
            cpwalk(n.E2,IN);
            cpwalk(n.E1,IN);
        }
        else if (OTbinary(op))
        {
            cpwalk(n.E1,IN);
            cpwalk(n.E2,IN);
        }

        if (OTdef(op))                  // if definition elem
        {
            assert(go.exptop == go.expnod.length);
            if (op == OPasm)
                vec_clear(IN);
            else if (!OTassign(op) || t.Eoper == OPind)
            {
                /* An ambiguous definition kills the copies with an operand it could
                 * change, which go.defkill holds
                 */
                vec_subass(IN, go.defkill);
            }
            else
                killCopies(t.Vsym, IN);

            /* If this is a copy elem in go.expnod[]   */
            /*      Set bit in IN.                     */
            if ((op == OPeq || op == OPstreq) && n.E1.Eoper == OPvar &&
                n.E2.Eoper == OPvar && n.Eexp)
                vec_setbit(n.Eexp,IN);
        }
        else if (op == OPvar && !nocp)  // if reference to variable v
        {
            Symbol* v = n.Vsym;

            //printf("Checking copyprop for '%s', ty=x%x\n", v.Sident.ptr,n.Ety);
            symbol_debug(v);
            const ty = n.Ety;
            uint sz = tysize(n.Ety);
            if (sz == -1 && !tyfunc(n.Ety))
                sz = cast(uint)type_size(v.Stype);

            elem* foundelem = null;
            Symbol* f;
            assert(go.exptop == go.expnod.length);

            /* Note active copy go.expnod[i] if it copies to the part of v that n is.
             * Returns: false if copies to it differ in where they copy from
             */
            bool consider(size_t i)
            {
                elem* c = go.expnod[i];
                assert(c);

                uint csz = tysize(c.E1.Ety);
                if (c.Eoper == OPstreq)
                    csz = cast(uint)type_size(c.ET);
                assert(cast(int)csz >= 0);

                //printf("  looking at: ("); WReqn(c); printf("), ty=x%x\n",c.E1.Ety);
                /* Not only must symbol numbers match, but      */
                /* offsets too (in case of arrays) and sizes    */
                /* (in case of unions).                         */
                if (v == c.E1.Vsym &&
                    n.Voffset >= c.E1.Voffset &&
                    n.Voffset + sz <= c.E1.Voffset + csz)
                {
                    if (foundelem)
                    {
                        if (c.E2.Vsym != f)
                            return false;
                    }
                    else
                    {
                        foundelem = c;
                        f = foundelem.E2.Vsym;
                    }
                }
                return true;
            }

            const(uint)[] list;
            if (copiesOf(v, list))
            {
                // the copies to v are among those with v as an operand
                foreach (i; list)
                {
                    if (vec_testbit(i, IN) && !consider(i))
                        goto noprop;
                }
            }
            else
            {
                for (size_t i = 0; (i = vec_index(i, IN)) < go.exptop; ++i) // for all active copy elems
                {
                    if (!consider(i))
                        goto noprop;
                }
            }
            if (foundelem)          /* if we can do the copy prop   */
            {
                debug if (debugc)
                {
                    printf("Copyprop, '%s'(%d) replaced with '%s'(%d)\n",
                        (v.Sident[0]) ? cast(char*)v.Sident.ptr : "temp".ptr, cast(int) v.Ssymnum,
                        (f.Sident[0]) ? cast(char*)f.Sident.ptr : "temp".ptr, cast(int) f.Ssymnum);
                }

                type* nt = n.ET;
                targ_size_t noffset = n.Voffset;
                el_copy(n,foundelem.E2);
                n.Ety = ty;    // retain original type
                n.ET = nt;
                n.Voffset += noffset - foundelem.E1.Voffset;

                /* original => rewrite
                 *  v = f
                 *  g = v   => g = f
                 *  f = x
                 *  d = g   => d = f !!error
                 * Therefore, if n is the rvalue of a copy, then recalc
                 */
                if (rvalueOf && rvalueOf.E2 is n && rvalueOf.Eexp)
                    recalc = rvalueOf.Eexp;

                ++changes;
            }
            //else printf("not found\n");
        noprop:
            {   }
        }
    }

    cpwalk(n, IN);
    return recalc;
}

/********************************
 * Remove dead assignments. Those are assignments to a variable v
 * for which there are no subsequent uses of v.
 */

private __gshared
{
    Barray!(elem*) assnod;      /* array of pointers to asg elems       */
    vec_t ambigref;             /* vector of assignment elems that      */
                                /* are referenced when an ambiguous     */
                                /* reference is done (as in* p or call) */
}

@trusted
public void rmdeadass(ref GlobalOptimizer go, ref BlockOpt bo, ref uint changes)
{
    if (debugc) printf("rmdeadass()\n");
    flowlv(bo);                     /* compute live variables       */
    foreach (b; bo.dfo[])         // for each block b
    {
        if (!b.Belem)          /* if no elems at all           */
            continue;
        if (b.Btry)            // if in try-block guarded body
            continue;
        const assnum = numasg(b.Belem);   // # of assignment elems
        if (assnum == 0)                  // if no assignment elems
            continue;

        assnod.setLength(assnum);         // pre-allocate sufficient room
        vec_t DEAD = vec_calloc(assnum);
        vec_t POSS = vec_calloc(assnum);

        ambigref = vec_calloc(assnum);
        assnod.setLength(0);
        accumda(b.Belem,DEAD,POSS);    // fill assnod[], compute DEAD and POSS
        assert(assnum == assnod.length);
        vec_free(ambigref);

        vec_orass(POSS,DEAD);   /* POSS |= DEAD                 */
        for (uint j = 0; (j = cast(uint) vec_index(j, POSS)) < assnum; ++j) // for each possible dead asg.
        {
            Symbol* v;      /* v = target of assignment     */
            elem* n;
            elem* nv;

            n = assnod[j];
            nv = n.E1;
            v = nv.Vsym;
            if (!symbol_isintab(v)) // not considered
                continue;
            //printf("assnod[%d]: ",j); WReqn(n); printf("\n");
            //printf("\tPOSS\n");
            /* If not positively dead but v is live on a    */
            /* successor to b, then v is live.              */
            //printf("\tDEAD=%d, live=%d\n",vec_testbit(j,DEAD),vec_testbit(v.Ssymnum,b.Boutlv));
            if (!vec_testbit(j,DEAD) && vec_testbit(v.Ssymnum,b.Boutlv))
                continue;
            /* volatile/shared variables are not dead              */
            if ((v.ty() | nv.Ety) & (mTYvolatile | mTYshared))
                continue;

            /* Do not mix up floating and integer variables
             * https://issues.dlang.org/show_bug.cgi?id=20363
             */
            if (OTbinary(n.Eoper))
            {
                elem* e2 = n.E2;
                if (e2.Eoper == OPvar &&
                    config.fpxmmregs &&
                    !tyfloating(v.Stype.Tty) != !tyfloating(e2.Vsym.Stype.Tty)
                   )
                    continue;
            }

            debug if (debugc)
            {
                printf("dead assignment (");
                WReqn(n);
                if (vec_testbit(j,DEAD))
                    printf(") DEAD\n");
                else
                    printf(") Boutlv\n");
            }
            elimass(n);
            ++changes;
        } /* foreach */
        vec_free(DEAD);
        vec_free(POSS);
    } /* for */
}

/***************************
 * Remove side effect of assignment elem.
 */

@trusted
public void elimass(elem* n)
{   elem* e1;

    switch (n.Eoper)
    {
        case OPvecsto:
            n.E2.Eoper = OPcomma;
            goto case OPeq;

        case OPeq:
        case OPstreq:
            /* (V=e) => (random constant,e)     */
            /* Watch out for (a=b=c) stuff!     */
            /* Don't screw up assnod[]. */
            n.Eoper = OPcomma;
            n.Ety |= n.E2.Ety & (mTYconst | mTYvolatile | mTYimmutable | mTYshared
                 | mTYfar
                );
            n.E1.Eoper = OPconst;
            break;

        /* Convert (V op= e) to (V op e)        */
        case OPaddass:
        case OPminass:
        case OPmulass:
        case OPdivass:
        case OPorass:
        case OPandass:
        case OPxorass:
        case OPmodass:
        case OPshlass:
        case OPshrass:
        case OPashrass:
            n.Eoper = cast(ubyte)opeqtoop(n.Eoper);
            break;

        case OPpostinc: /* (V i++ c) => V       */
        case OPpostdec: /* (V i-- c) => V       */
            e1 = n.E1;
            el_free(n.E2);
            el_copy(n,e1);
            el_free(e1);
            break;

        case OPnegass:
            n.Eoper = OPneg;
            break;

        case OPbtc:
        case OPbtr:
        case OPbts:
            n.Eoper = OPbt;
            break;

        case OPcmpxchg:
            n.Eoper = OPcomma;
            n.E2.Eoper = OPcomma;
            break;

        default:
            assert(0);
    }
}

/************************
 * Compute number of =,op=,i++,i--,--i,++i elems.
 * (Unambiguous assignments only. Ambiguous ones would always be live.)
 * Some compilers generate better code for ?: than if-then-else.
 */

@trusted
private uint numasg(elem* e)
{
    assert(e);
    if (OTassign(e.Eoper) && e.E1.Eoper == OPvar)
    {
        e.Nflags |= NFLassign;
        return 1 + numasg(e.E1) + (OTbinary(e.Eoper) ? numasg(e.E2) : 0);
    }
    e.Nflags &= ~NFLassign;
    return OTunary(e.Eoper) ? numasg(e.E1) :
           OTbinary(e.Eoper) ? numasg(e.E1) + numasg(e.E2) : 0;
}

/******************************
 * Tree walk routine for rmdeadass().
 *      DEAD    =       assignments which are dead
 *      POSS    =       assignments which are possibly dead
 * The algorithm is basically:
 *      if we have an assignment to v,
 *              for all defs of v in POSS
 *                      set corresponding bits in DEAD
 *              set bit for this def in POSS
 *      if we have a reference to v,
 *              clear all bits in POSS that are refs of v
 */

@trusted
private void accumda(elem* n,vec_t DEAD, vec_t POSS)
{
  LtailRecurse:
    assert(n && DEAD && POSS);
    const op = n.Eoper;
    switch (op)
    {
        case OPcolon:
        case OPcolon2:
        {
            vec_t Pl = vec_clone(POSS);
            vec_t Pr = vec_clone(POSS);
            vec_t Dl = vec_calloc(vec_numbits(POSS));
            vec_t Dr = vec_calloc(vec_numbits(POSS));
            accumda(n.E1,Dl,Pl);
            accumda(n.E2,Dr,Pr);

            /* D |= P & (Dl & Dr) | ~P & (Dl | Dr)  */
            /* P = P & (Pl & Pr) | ~P & (Pl | Pr)   */
            /*   = Pl & Pr | ~P & (Pl | Pr)         */
            const vecdim = vec_dim(DEAD);
            foreach (i; 0 .. vecdim)
            {
                DEAD[i] |= (POSS[i] & Dl[i] & Dr[i]) |
                           (~POSS[i] & (Dl[i] | Dr[i]));
                POSS[i] = (Pl[i] & Pr[i]) | (~POSS[i] & (Pl[i] | Pr[i]));
            }
            vec_free(Pl); vec_free(Pr); vec_free(Dl); vec_free(Dr);
            break;
        }

        case OPandand:
        case OPoror:
        {
            accumda(n.E1,DEAD,POSS);
            // Substituting into the above equations Pl=P and Dl=0:
            // D |= Dr - P
            // P = Pr
            vec_t Pr = vec_clone(POSS);
            vec_t Dr = vec_calloc(vec_numbits(POSS));
            accumda(n.E2,Dr,Pr);
            vec_subass(Dr,POSS);
            vec_orass(DEAD,Dr);
            vec_copy(POSS,Pr);
            vec_free(Pr); vec_free(Dr);
            break;
        }

        case OPvar:
        {
            Symbol* v = n.Vsym;
            targ_size_t voff = n.Voffset;
            uint vsize = tysize(n.Ety);

            // We have a reference. Clear all bits in POSS that
            // could be referenced.

            foreach (const i; 0 .. assnod.length)
            {
                elem* ti = assnod[i].E1;
                if (v == ti.Vsym &&
                    ((vsize == -1 || tysize(ti.Ety) == -1) ||
                     // If symbol references overlap
                     (voff + vsize > ti.Voffset &&
                      ti.Voffset + tysize(ti.Ety) > voff)
                    )
                   )
                {
                    vec_clearbit(i,POSS);
                }
            }
            break;
        }

        case OPasm:         // reference everything
            foreach (const i; 0 .. assnod.length)
                vec_clearbit(i,POSS);
            break;

        case OPbt:
            accumda(n.E1,DEAD,POSS);
            accumda(n.E2,DEAD,POSS);
            vec_subass(POSS,ambigref);      // remove possibly refed
            break;

        case OPind:
        case OPucall:
        case OPucallns:
        case OPvp_fp:
            accumda(n.E1,DEAD,POSS);
            vec_subass(POSS,ambigref);      // remove possibly refed
                                            // assignments from list
                                            // of possibly dead ones
            break;

        case OPconst:
            break;

        case OPcall:
        case OPcallns:
        case OPmemcpy:
        case OPstrcpy:
        case OPmemset:
            accumda(n.E2,DEAD,POSS);
            goto case OPstrlen;

        case OPstrlen:
            accumda(n.E1,DEAD,POSS);
            vec_subass(POSS,ambigref);      // remove possibly refed
                                            // assignments from list
                                            // of possibly dead ones
            break;

        case OPstrcat:
        case OPstrcmp:
        case OPmemcmp:
            accumda(n.E1,DEAD,POSS);
            accumda(n.E2,DEAD,POSS);
            vec_subass(POSS,ambigref);      // remove possibly refed
                                            // assignments from list
                                            // of possibly dead ones
            break;

        default:
            if (OTassign(op))
            {
                elem* t;

                if (ERTOL(n))
                    accumda(n.E2,DEAD,POSS);
                t = n.E1;
                // if not (v = expression) then gen refs of left tree
                if (op != OPeq && op != OPstreq)
                    accumda(n.E1,DEAD,POSS);
                else if (OTunary(t.Eoper))         // if (*e = expression)
                    accumda(t.E1,DEAD,POSS);
                else if (OTbinary(t.Eoper))
                {
                    accumda(t.E1,DEAD,POSS);
                    accumda(t.E2,DEAD,POSS);
                }
                if (!ERTOL(n) && op != OPnegass)
                    accumda(n.E2,DEAD,POSS);

                // if unambiguous assignment, post all possibilities
                // to DEAD
                if ((op == OPeq || op == OPstreq) && t.Eoper == OPvar)
                {
                    uint tsz = tysize(t.Ety);
                    if (n.Eoper == OPstreq)
                        tsz = cast(uint)type_size(n.ET);
                    foreach (const i; 0 .. assnod.length)
                    {
                        elem* ti = assnod[i].E1;

                        uint tisz = tysize(ti.Ety);
                        if (assnod[i].Eoper == OPstreq)
                            tisz = cast(uint)type_size(assnod[i].ET);

                        // There may be some problem with this next
                        // statement with unions.
                        if (ti.Vsym == t.Vsym &&
                            ti.Voffset == t.Voffset &&
                            tisz == tsz &&
                            !(t.Ety & (mTYvolatile | mTYshared)) &&
                            //t.Vsym.Sflags & SFLdistinct &&
                            vec_testbit(i,POSS))
                        {
                            vec_setbit(i,DEAD);
                        }
                    }
                }

                // if assignment operator, post this def to POSS
                if (n.Nflags & NFLassign)
                {
                    const i = assnod.length;
                    vec_setbit(i,POSS);

                    // if variable could be referenced by a pointer
                    // or a function call, mark the assignment in
                    // ambigref
                    if (!(t.Vsym.Sflags & SFLdistinct))
                    {
                        vec_setbit(i,ambigref);

                        debug if (debugc)
                        {
                            printf("ambiguous lvalue: ");
                            WReqn(n);
                            printf("\n");
                        }
                    }

                    assnod.push(n);
                }
            }
            else if (OTrtol(op))
            {
                accumda(n.E2,DEAD,POSS);
                n = n.E1;
                goto LtailRecurse;              //  accumda(n.E1,DEAD,POSS);
            }
            else if (OTbinary(op))
            {
                accumda(n.E1,DEAD,POSS);
                n = n.E2;
                goto LtailRecurse;              //  accumda(n.E2,DEAD,POSS);
            }
            else if (OTunary(op))
            {
                n = n.E1;
                goto LtailRecurse;              //  accumda(n.E1,DEAD,POSS);
            }
            break;
    }
}


/***************************
 * Mark all dead variables. Only worry about register candidates.
 * Compute live ranges for register candidates.
 * Be careful not to compute live ranges for members of structures (CLMOS).
 */
@trusted
public void deadvar()
{
        assert(bo.dfo);

        /* First, mark each candidate as dead.  */
        /* Initialize vectors for live ranges.  */
        foreach (s; globsym[])
        {
            if (s.Sflags & SFLdistinct)
            {
                s.Sflags |= SFLdead;
                if (s.Sflags & GTregcand)
                {
                    s.Srange = vec_realloc(s.Srange, bo.dfo.length);
                    vec_clear(s.Srange);
                }
            }
        }

        /* Go through trees and "liven" each one we see.        */
        foreach (i, b; bo.dfo[])
            if (b.Belem)
                dvwalk(b.Belem,cast(uint)i);

        /* Compute live variables. Set bit for block in live range      */
        /* if variable is in the IN set for that block.                 */
        flowlv(bo);                       /* compute live variables       */
        foreach (j, b; bo.dfo[])
        {
            for (size_t i = 0; (i = vec_index(i, b.Binlv)) < globsym.length; ++i)
                if (vec_t r = globsym[i].Srange)
                    vec_setbit(j, r);
        }

        /* Print results        */
        foreach (i, s; globsym[])
        {
            if (s.Sflags & SFLdead && s.Sclass != SC.parameter && s.Sclass != SC.regpar)
                s.Sflags &= ~GTregcand;    // do not put dead variables in registers
            debug
            {
                auto p = cast(char*) s.Sident.ptr ;
                if (s.Sflags & SFLdead)
                    if (debugc) printf("Symbol %d '%s' is dead\n",cast(int) i,p);
                if (debugc && s.Srange /*&& s.Sclass != CLMOS*/)
                {
                    printf("Live range for %d '%s': ",cast(int) i,p);
                    vec_println(s.Srange);
                }
            }
        }
}


/*****************************
 * Tree walk support routine for deadvar().
 * Input:
 *      n = elem to look at
 *      i = block index
 */
@trusted
private void dvwalk(elem* n,uint i)
{
    for (; true; n = n.E1)
    {
        assert(n);
        if (n.Eoper == OPvar || n.Eoper == OPrelconst)
        {
            Symbol* s = n.Vsym;

            s.Sflags &= ~SFLdead;
            if (s.Srange)
                vec_setbit(i,s.Srange);
        }
        else if (!OTleaf(n.Eoper))
        {
            if (OTbinary(n.Eoper))
                dvwalk(n.E2,i);
            continue;
        }
        break;
    }
}

/*********************************
 * Optimize very busy expressions (VBEs).
 */

@trusted
public void verybusyexp(ref GlobalOptimizer go, ref BlockOpt bo, ref uint changes)
{
    if (debugc) printf("verybusyexp()\n");

    flowvbe(go, bo);                  /* compute VBEs                 */
    if (go.exptop <= 1) return;        /* if no VBEs                   */
    assert(go.expblk.length);
    if (blockinit(bo))
        return;                     // can't handle ASM blocks
    compdom(bo);                    /* compute dominators           */
    /*setvecdim(go.exptop);*/
    genkillae(go, bo);              /* compute Bgen and Bkill for   */
                                    /* AEs                          */
    /*chkvecdim(go.exptop,0);*/

    vec_t blockseen = vec_calloc(bo.dfo.length); // which blocks we have visited

    /****************************
     * Returns: true if elem j is killed somewhere
     * between b and bp.
     */
    @trusted
    int killed(uint j,block* bp,block* b)
    {
        if (bp == b || vec_testbit(bp.Bdfoidx,blockseen))
            return false;
        if (vec_testbit(j,bp.Bkill))
            return true;
        vec_setbit(bp.Bdfoidx,blockseen);      /* mark as visited              */
        foreach (bl; bp.Bpred[])
            if (killed(j,bl,b))
                return true;
        return false;
    }

    /***************************
     * Params:
     *      b =    block where we want to put the VBE
     *      bp =   block somewhere between b and block containing j
     *      j =     VBE expression elem candidate (index into go.expnod[])
     * Returns: true if there is a path from b to bp along which
     * elem j is not used.
     */
    @trusted
    int ispath(ref GlobalOptimizer go, uint j, block* bp, block* b)
    {
        /*chkvecdim(go.exptop,0);*/
        if (bp == b) return true;              /* the trivial case             */
        if (vec_testbit(bp.Bdfoidx,blockseen))
            return false;                      /* already seen this block      */
        vec_setbit(bp.Bdfoidx,blockseen);      /* we've visited this block     */

        /* false if elem j is used in block bp (and reaches the end     */
        /* of bp, indicated by it being an AE in Bgen)                  */
        assert(go.exptop == go.expnod.length);
        for (size_t i = 0; (i = vec_index(i, bp.Bgen)) < go.exptop; ++i) // look thru used expressions
        {
            if (i != j && go.expnod[i] && el_match(go.expnod[i],go.expnod[j]))
                return false;
        }

        /* Not used in bp, see if there is a path through a predecessor */
        /* of bp                                                        */
        foreach (bl; bp.Bpred[])
            if (ispath(go, j, bl, b))
                return true;

        return false;           /* j is used along all paths            */
    }


    /* Go backwards through dfo so that VBEs are evaluated as       */
    /* close as possible to where they are used.                    */
    foreach_reverse (i, b; bo.dfo[])     // for each block
    {
        int done;

        /* Do not hoist things to blocks that do not            */
        /* divide the flow of control.                          */

        switch (b.bc)
        {
            case BC.iftrue:
            case BC.switch_:
                break;

            default:
                continue;
        }

        /* Find pointer to last statement in current elem */
        elem** pn = &(b.Belem);
        if (*pn)
        {
            pn = el_scancommas(pn);
            /* If last statement has side effects,  */
            /* don't do these VBEs. Potentially we  */
            /* could by assigning the result to     */
            /* a temporary, and rewriting the tree  */
            /* from (n) to (T=n,T) and installing   */
            /* the VBE as (T=n,VBE,T). This         */
            /* may not buy us very much, so we will */
            /* just skip it for now.                */
            /*if (sideeffect(*pn))*/
            if (!(*pn).Eexp)
                continue;
        }

        /* Eliminate all elems that have already been           */
        /* hoisted (indicated by go.expnod[] == 0).                */
        /* Constants are not useful as VBEs.                    */
        /* Eliminate all elems from Bout that are not in blocks */
        /* that are dominated by b.                             */
        static if (0)
        {
            printf("block %d Bout = ",i);
            vec_println(b.Bout);
        }
        done = true;
        assert(go.exptop == go.expnod.length);
        for (size_t j = 0; (j = vec_index(j, b.Bout)) < go.exptop; ++j)
        {
            if (go.expnod[j] == null ||
                !!OTleaf(go.expnod[j].Eoper) ||
                !dom(bo, b,go.expblk[j]))
                vec_clearbit(j,b.Bout);
            else
                done = false;
        }
        if (done) continue;

        /* Eliminate from Bout all elems that are killed by     */
        /* a block between b and that elem.                     */
        static if (0)
        {
            printf("block %d Bout = ",i);
            vec_println(b.Bout);
        }
        assert(go.exptop == go.expnod.length);
        for (size_t j = 0; (j = vec_index(j, b.Bout)) < go.exptop; ++j)
        {
            vec_clear(blockseen);
            foreach (bl; go.expblk[j].Bpred[])
            {
                if (killed(cast(uint)j,bl,b))
                {
                    vec_clearbit(j,b.Bout);
                    break;
                }
            }
        }

        /* For each elem still left, make sure that there       */
        /* exists a path from b to j along which there is       */
        /* no other use of j (else it would be a CSE, and       */
        /* it would be a waste of time to hoist it).            */
        static if (0)
        {
            printf("block %d Bout = ",i);
            vec_println(b.Bout);
        }

        assert(go.exptop == go.expnod.length);
        for (size_t j = 0; (j = vec_index(j, b.Bout)) < go.exptop; ++j)
        {
            vec_clear(blockseen);
            foreach (bl; go.expblk[j].Bpred[])
            {
                if (ispath(go, cast(uint) j, bl, b))
                    goto L2;
            }
            vec_clearbit(j,b.Bout);        /* thar ain't no path   */
        L2:
        }


        /* For each elem that appears more than once in Bout    */
        /*      We have a VBE.                                  */
        static if (0)
        {
            printf("block %d Bout = ",i);
            vec_println(b.Bout);
        }

        for (size_t j = 0; (j = vec_index(j, b.Bout)) < go.exptop; ++j)
        {
            size_t k;
            for (k = j + 1; k < go.exptop; k++)
            {   if (vec_testbit(k,b.Bout) &&
                        el_match(go.expnod[j],go.expnod[k]))
                            goto foundvbe;
            }
            continue;               /* no VBE here          */

        foundvbe:                   /* we got one           */
            debug
            {
                if (debugc)
                {   printf("VBE %d,%d, block %d (", cast(int)j, cast(int)k, cast(int) i);
                    WReqn(go.expnod[j]);
                    printf(");\n");
                }
            }
            *pn = el_bin(OPcomma,(*pn).Ety,
                         el_copytree(go.expnod[j]),*pn);

            /* Mark all the vbe elems found but one (the    */
            /* go.expnod[j] one) so that the expression will   */
            /* only be hoisted again if other occurrences   */
            /* of the expression are found later. This      */
            /* will substitute for the fact that the        */
            /* el_copytree() expression does not appear in go.expnod[]. */
            const l = k;
            do
            {
                if (k == l || (vec_testbit(k,b.Bout) &&
                    el_match(go.expnod[j],go.expnod[k])))
                {
                    /* Fix so nobody else will      */
                    /* vbe this elem                */
                    go.expnod[k] = null;
                    vec_clearbit(k,b.Bout);
                }
            } while (++k < go.exptop);
            changes++;
        } /* foreach */
    } /* for */
    vec_free(blockseen);
}
