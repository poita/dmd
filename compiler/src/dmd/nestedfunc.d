/**
 * Which functions have functions nested in them (for the inliner and the
 * backend's direct lowering), kept apart from dmd.inline so that the front end
 * library does not depend on the backend.
 *
 * Copyright:   Copyright (C) 1999-2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/nestedfunc.d, _nestedfunc.d)
 */
module dmd.nestedfunc;

import dmd.dsymbol : Dsymbol;
import dmd.func : FuncDeclaration;

/// The functions that have a function nested in them, directly or deeper, or in code inlined into them
private __gshared bool[void*] declaresNested;

/// Forget what was recorded in this compiler session (for deinitializeDMD)
public void deinitializeNestedFunctions()
{
    declaresNested = null;
}

/// Records that `nested` is declared inside the functions around it
public void noteNestedFunction(FuncDeclaration nested)
{
    for (Dsymbol p = nested.toParent2(); p; p = p.toParent2())
        if (auto f = p.isFuncDeclaration())
        {
            if (cast(void*)f in declaresNested)
                break;              // the ones around it are recorded already
            declaresNested[cast(void*)f] = true;
        }
}

/// Records that a function may be nested in `fd` (through code inlined into it)
public void noteDeclaresNested(FuncDeclaration fd)
{
    declaresNested[cast(void*)fd] = true;
}

/// Returns: whether a function may be nested in `fd` or in code inlined into it
public bool declaresNestedFunction(FuncDeclaration fd)
{
    return (cast(void*)fd in declaresNested) !is null;
}

/// Called for each direct call `caller` makes to `callee` during semantic, set by the
/// compiler driver to the front-end inliner's bookkeeping (dmd.inline.noteCall); null
/// in the front end library, which does no inlining
public __gshared void function(FuncDeclaration caller, FuncDeclaration callee) noteCallHook;
