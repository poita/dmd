/**
The state of the thread-local BlkInfo cache of core.internal.gc.blkcache, and the fast
path of appending to an array through it.

These are apart from core.internal.gc.blkcache, which imports core.thread.threadbase,
because templates that inline the fast path make each module using them import this one:
on Windows an import of core.thread.threadbase from there closes a cycle of module
constructors through core.runtime.
*/
module core.internal.gc.appendcache;

import core.memory;

alias BlkInfo = GC.BlkInfo;

/**
  cache for the lookup of the block info
  */
package enum N_CACHE_BLOCKS = 8;

static if (N_CACHE_BLOCKS != 1)
{
    //version=random_cache; // uncomment to test random cache strategy, as in core.internal.gc.blkcache

    // ensure N_CACHE_BLOCKS is power of 2.
    static assert(!((N_CACHE_BLOCKS - 1) & N_CACHE_BLOCKS));
}

/* The thread's cache state, in one thread local variable so that a lookup finds
 * all of it at once: thread locals are reached through a call on some platforms
 */
package struct BlkCacheState
{
    BlkInfo* storage;
    static if (N_CACHE_BLOCKS != 1)
    {
        version (random_cache)
            int nextRndNum;
        int nextBlkIdx;     // the head: the entry put in or found last
    }
}

// note this is TLS, so no need to sync.
package BlkCacheState __blkcacheState;

/**
 * Set the used length of the block of `slice` to `newUsed` bytes in place, when
 * the block is the cache entry found or put in last and the array ends where its
 * used part does, as when one array is appended to again and again
 * Returns: whether it was set
 */
pragma(inline, true)
bool __appendCachedInPlace(void[] slice, size_t newUsed) nothrow @nogc @trusted
{
    import core.internal.gc.blockmeta : __expandUsedInPlace;
    auto state = &__blkcacheState;
    BlkInfo* ptr = state.storage;
    if (ptr is null)
        return false;
    static if (N_CACHE_BLOCKS != 1)
        ptr += state.nextBlkIdx;
    auto base = ptr.base;
    if (!base || base > slice.ptr || cast(size_t)(slice.ptr - base) >= ptr.size)
        return false;
    return __expandUsedInPlace(ptr, slice, newUsed);
}
