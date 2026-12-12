/// Backend kernel prototype, part 2: CFG analysis, global value numbering with loop-invariant code motion, dead code elimination.
module kopt;
import kssa;

__gshared
{
    Vec!uint rpoList;        // reachable blocks in reverse postorder
    Vec!uint loopEnd;        // per block: for loop headers, the largest rpo index of a block in the loop
    Vec!uint loopParent;     // per block: for loop headers, the enclosing loop header
    Vec!uint preheader;      // per block: for loop headers, the block to hoist into, or none
    Vec!uint work;           // work list
    Vec!uint uses;           // per instruction: uses by live instructions
    Vec!uint addrUses;       // per instruction: uses as the address of a load or store
    Vec!ubyte dfsState; Vec!uint dfsStack; Vec!uint dfsIter;
}

uint nsuccs(ref Blk b) { final switch (b.term) { case Term.none: case Term.ret: case Term.retv: case Term.exit: return 0; case Term.jmp: return 1; case Term.br: return 2; case Term.sw: return b.s1; } }
uint succ(ref Blk b, uint k) { if (b.term == Term.sw) return swsucc[b.s0 + k]; return k ? b.s1 : b.s0; }

bool dominates(uint a, uint b)
{
    const ra = B[a].rpo;
    while (B[b].rpo > ra) b = B[b].idom;
    return a == b;
}

void analyzeCfg()
{
    const nb = B.n;
    dfsState.setLen(nb); dfsIter.setLen(nb); loopEnd.setLen(nb); loopParent.setLen(nb); preheader.setLen(nb);
    foreach (i; 0 .. nb) { dfsState[i] = 0; B[i].reach = false; }
    // iterative depth-first search, postorder
    rpoList.setLen(nb);
    uint npost = 0;
    dfsStack.n = 0; dfsStack.push(entry); dfsState[entry] = 1; dfsIter[entry] = 0;
    while (dfsStack.n)
    {
        const b = dfsStack[dfsStack.n - 1];
        const ns = nsuccs(B[b]);
        if (dfsIter[b] < ns)
        {
            const s = succ(B[b], dfsIter[b]++);
            if (!dfsState[s]) { dfsState[s] = 1; dfsIter[s] = 0; dfsStack.push(s); }
        }
        else { dfsStack.n--; rpoList[npost++] = b; }
    }
    // reverse
    foreach (i; 0 .. npost / 2) { const t = rpoList[i]; rpoList[i] = rpoList[npost - 1 - i]; rpoList[npost - 1 - i] = t; }
    rpoList.n = npost;
    foreach (i; 0 .. npost) { auto b = &B[rpoList[i]]; b.rpo = i; b.reach = true; b.idom = none; b.loop = none; }
    // dominators (Cooper, Harvey, Kennedy)
    B[entry].idom = entry;
    bool changed = true;
    while (changed)
    {
        changed = false;
        foreach (i; 1 .. npost)
        {
            const b = rpoList[i];
            uint nid = none;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
            {
                uint p = edges[e].from;
                if (!B[p].reach || B[p].idom == none) continue;
                if (nid == none) { nid = p; continue; }
                uint q = nid;
                while (p != q)
                {
                    while (B[p].rpo > B[q].rpo) p = B[p].idom;
                    while (B[q].rpo > B[p].rpo) q = B[q].idom;
                }
                nid = p;
            }
            if (B[b].idom != nid) { B[b].idom = nid; changed = true; }
        }
    }
    // loops: a header is the target of an edge from a block it dominates; a loop is the rpo range header .. last latch
    foreach (i; 0 .. npost)
    {
        const b = rpoList[i];
        loopEnd[b] = none; preheader[b] = none; loopParent[b] = none;
        uint fwd = none, nfwd = 0;
        for (uint e = B[b].predHead; e != none; e = edges[e].next)
        {
            const p = edges[e].from;
            if (!B[p].reach) continue;
            if (B[p].rpo >= i) { if (dominates(b, p)) { if (loopEnd[b] == none || B[p].rpo > loopEnd[b]) loopEnd[b] = B[p].rpo; } }
            else { fwd = p; nfwd++; }
        }
        if (loopEnd[b] != none && nfwd == 1 && B[fwd].term == Term.jmp) preheader[b] = fwd;
    }
    // nesting: a stack of open loops while walking in rpo
    dfsStack.n = 0;
    foreach (i; 0 .. npost)
    {
        const b = rpoList[i];
        while (dfsStack.n && loopEnd[dfsStack[dfsStack.n - 1]] < i) dfsStack.n--;
        if (loopEnd[b] != none)
        {
            loopParent[b] = dfsStack.n ? dfsStack[dfsStack.n - 1] : none;
            foreach (k; 0 .. dfsStack.n) if (loopEnd[dfsStack[k]] < loopEnd[b]) loopEnd[dfsStack[k]] = loopEnd[b];   // keep ranges nested
            dfsStack.push(b);
        }
        B[b].loop = dfsStack.n ? dfsStack[dfsStack.n - 1] : none;
    }
}

bool isPureOp(Op op) { return op >= Op.add && op <= Op.funary; }
bool isHoistable(Op op) { return (op >= Op.add && op <= Op.cmp) || (op >= Op.fadd && op <= Op.funary); }
bool isVirtual(Op op) { return op == Op.konst || op == Op.frameaddr || op == Op.globaddr; }
bool hasB(Op op) { return (op >= Op.add && op <= Op.rol) || op == Op.cmp || (op >= Op.sdiv && op <= Op.fdiv) || op == Op.fcmp || op == Op.store || op == Op.memcpy; }

bool definedOutside(uint v, uint header)
{
    if (isVirtual(ins[v].op)) return true;
    return B[blockOf[v]].rpo < B[header].rpo;
}

/// One forward pass in reverse postorder: operands are resolved, pure instructions are value numbered
/// against the dominator tree, and loop-invariant ones move to the preheader of the outermost loop they are invariant in.
void gvnLicm()
{
    if (++hgen == 0) { hstamp[] = 0; hgen = 1; }
    hoistNext.setLen(ins.n + 64);
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        cur = bi;
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            foreach (k; 0 .. ins[p].b) phiops[ins[p].a + k] = resolve(phiops[ins[p].a + k]);
            tryRemoveTrivialPhi(p);
        }
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            const op = i.op;
            if (op <= Op.globaddr) continue;        // nop, copy, konst, param, phi, addresses
            if (op == Op.call || op == Op.opaque) { foreach (k; 0 .. i.b) args[i.a + k] = resolve(args[i.a + k]); continue; }
            i.a = resolve(i.a);
            if (hasB(op)) i.b = resolve(i.b);
            if (!isPureOp(op)) continue;
            // fold what resolving made constant
            if (op <= Op.sar && isConst(i.a) && isConst(i.b)) { const r = binop(op, i.ty, i.a, i.b); ins[v].op = Op.copy; ins[v].a = r; continue; }
            if (op == Op.cmp && isConst(i.a) && isConst(i.b)) { const r = cmpop(cast(Cond)i.c, i.ty, i.a, i.b); ins[v].op = Op.copy; ins[v].a = r; continue; }
            // value numbering
            uint h = hashKey(op, i.ty, i.a, i.b, i.c);
            bool replaced = false;
            for (;; h = (h + 1) & ((1 << HBITS) - 1))
            {
                if (hstamp[h] != hgen) { hstamp[h] = hgen; htab[h] = v; break; }
                const w = htab[h];
                const j = &ins[w];
                if (j.op == op && j.ty == i.ty && j.a == i.a && j.b == i.b && j.c == i.c)
                {
                    if (dominates(blockOf[w], bi)) { i.op = Op.copy; i.a = w; statGvn++; replaced = true; }
                    else htab[h] = v;
                    break;
                }
            }
            if (replaced) continue;
            // loop-invariant code motion
            uint L = blk.loop, target = none;
            if (L != none && isHoistable(op))
            {
                while (L != none && preheader[L] != none && definedOutside(i.a, L) && (!hasB(op) || definedOutside(i.b, L)))
                {
                    target = preheader[L];
                    L = loopParent[L];
                }
                if (target != none)
                {
                    i.fl |= Fhoisted; blockOf[v] = target; hoistNext[v] = none;
                    if (B[target].hoistTail == none) B[target].hoistHead = v; else hoistNext[B[target].hoistTail] = v;
                    B[target].hoistTail = v;
                    statHoisted++;
                }
            }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            blk.cond = resolve(blk.cond);
            if (blk.retHi != none) blk.retHi = resolve(blk.retHi);
        }
    }
}

private void mark(uint v, bool addr = false)
{
    pragma(inline, true);
    uses[v]++;
    if (addr) addrUses[v]++;
    if (!(ins[v].fl & Flive)) { ins[v].fl |= Flive; work.push(v); }
}

/// Mark live instructions from the roots (side effects and block terminators) and count uses
void dce()
{
    const n = ins.n;
    uses.setLen(n); addrUses.setLen(n);
    import core.stdc.string : memset;
    memset(uses.p, 0, n * 4); memset(addrUses.p, 0, n * 4);
    work.n = 0;
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            const op = ins[v].op;
            if (op == Op.store || op == Op.call || op == Op.opaque || op == Op.memcpy) { ins[v].fl |= Flive; work.push(v); }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw) mark(blk.cond);
        if (blk.term == Term.retv && blk.retHi != none) mark(blk.retHi);
    }
    while (work.n)
    {
        const v = work[--work.n];
        const i = &ins[v];
        switch (i.op)
        {
            case Op.konst: case Op.param: case Op.frameaddr: case Op.globaddr: break;
            case Op.phi: foreach (k; 0 .. i.b) mark(phiops[i.a + k]); break;
            case Op.call: case Op.opaque: foreach (k; 0 .. i.b) mark(args[i.a + k]); break;
            case Op.load: mark(i.a, true); break;
            case Op.store: mark(i.a, true); mark(i.b); break;
            default:
                mark(i.a);
                if (hasB(i.op)) mark(i.b);
                break;
        }
    }
}
