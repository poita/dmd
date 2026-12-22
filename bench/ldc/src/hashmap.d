/// open-addressing hash map template with linear probing: insert, find, erase
import bench;
nothrow @nogc:

struct Map(K, V)
{
nothrow @nogc @safe:
    struct Slot { K key; V value; ubyte state; }     // state 0 empty, 1 used, 2 erased
    Slot[] slots;
    size_t used;

    static size_t hash(K k)
    {
        ulong h = k;
        h ^= h >> 33; h *= 0xff51afd7ed558ccdUL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53UL; h ^= h >> 33;
        return cast(size_t)h;
    }
    V* find(K k) return
    {
        const mask = slots.length - 1;
        for (size_t i = hash(k) & mask;; i = (i + 1) & mask)
        {
            auto s = &slots[i];
            if (s.state == 0) return null;
            if (s.state == 1 && s.key == k) return &s.value;
        }
    }
    void put(K k, V v)
    {
        if (auto p = find(k)) { *p = v; return; }
        const mask = slots.length - 1;
        size_t i = hash(k) & mask;
        while (slots[i].state == 1) i = (i + 1) & mask;
        slots[i] = Slot(k, v, 1);
        used++;
    }
    bool remove(K k)
    {
        const mask = slots.length - 1;
        for (size_t i = hash(k) & mask;; i = (i + 1) & mask)
        {
            auto s = &slots[i];
            if (s.state == 0) return false;
            if (s.state == 1 && s.key == k) { s.state = 2; used--; return true; }
        }
    }
}

enum N = 50_000;
__gshared Map!(uint, uint) m;
__gshared uint[] keys;

extern(C) void setup()
{
    Rng r;
    m.slots = array!(Map!(uint, uint).Slot)(1 << 17);
    keys = array!uint(N);
    foreach (ref k; keys) k = cast(uint)r.next();
}

extern(C) ulong kernel()
{
    foreach (ref s; m.slots) s = s.init;
    m.used = 0;
    foreach (i, k; keys) m.put(k, cast(uint)i);
    ulong sum;
    foreach (round; 0 .. 4)
        foreach (k; keys)
        {
            if (auto p = m.find(k)) sum += *p;
            if (auto p = m.find(k + 1)) sum ^= *p;
        }
    foreach (i, k; keys) if (i & 1) m.remove(k);
    foreach (k; keys) if (m.find(k)) sum++;
    return sum + m.used;
}
