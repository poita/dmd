/**
 * Compiler implementation of the
 * $(LINK2 https://www.dlang.org, D programming language).
 *
 * Copyright:   Copyright (C) 1985-1998 by Symantec
 *              Copyright (C) 2000-2026 by The D Language Foundation, All Rights Reserved
 * Authors:     $(LINK2 https://www.digitalmars.com, Walter Bright)
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/mem.d, backend/mem.d)
 * Coverage:    https://codecov.io/gh/dlang/dmd/src/master/compiler/src/dmd/backend/mem.d
 */


module dmd.backend.mem;

import core.stdc.stdlib : malloc, calloc, realloc, free;
import core.stdc.string : strdup;

import dmd.backend.global : err_nomem;

nothrow:
@nogc:
@safe:

@trusted
char* mem_strdup(const char* s)
{
    auto p = strdup(s);
    if (!p && s)
        err_nomem();
    return p;
}

@trusted
void* mem_malloc(size_t u)
{
    auto p = malloc(u);
    if (!p && u)
        err_nomem();
    return p;
}

/* Memory that is never freed (see mem_ffree): cut from the chunks of the compiler's
 * own allocator, which takes less time than malloc and less memory per allocation.
 */
private __gshared void* fheap;
private __gshared size_t fleft;

@trusted
void* mem_fmalloc(size_t u)
{
    import dmd.root.rmem : chunkAlloc, CHUNK_SIZE;
    u = (u + 15) & ~cast(size_t)15;
    if (u > fleft)
    {
        if (u > CHUNK_SIZE / 8)
            return mem_malloc(u);
        fheap = chunkAlloc();
        fleft = CHUNK_SIZE & ~cast(size_t)15;
    }
    void* p = fheap;
    fheap += u;
    fleft -= u;
    return p;
}

@trusted
void* mem_calloc(size_t u)
{
    auto p = calloc(u, 1);
    if (!p && u)
        err_nomem();
    return p;
}

@trusted
void mem_free(void* p) { free(p); }

void mem_ffree(void *) { }
