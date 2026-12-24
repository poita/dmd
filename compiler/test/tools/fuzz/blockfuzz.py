#!/usr/bin/env python3
"""Random D programs that move blocks of memory, for differential testing.

They are for the parts of the code generators that treat neighbouring values
as one: vectors made of adjacent loads and stores (also in loops, and needed
after calls), pairs of registers, copies of small static arrays and structs of
odd sizes, and results of calls that are such arrays. Each function gets
pointers into global arrays, which may overlap. Other functions move small
structs between variables and memory and change their fields: swaps, copies
through pointers that may be equal, by value and by reference.

The program prints a digest of the global arrays after each call from main. It
is -betterC code.

Usage: blockfuzz.py SEED > prog.d
"""

import argparse
import random

TYPES = ["ubyte", "short", "int", "uint", "long", "ulong", "float", "double"]
LEN = 64

PRELUDE = """import core.stdc.stdio;
__gshared ulong H = 14695981039346656037UL; __gshared int count;
void h(ulong x) { H = (H ^ x) * 0x100000001B3UL; H ^= H >> 29; }
void digest(T, size_t N)(ref T[N] a)
{
    foreach (i, x; a)
    {
        static if (is(T == float) || is(T == double)) { double d = x; h(d != d ? 1 : *cast(ulong*) &d); }
        else h(cast(ulong) x);
    }
}
pragma(inline, false) void nop() { count++; }
// needs many floating point registers, also across calls
pragma(inline, false) void busy(double* v, int n)
{
    double a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], k = v[7];
    foreach (i; 0 .. n) { a = b - a; b += c; c = d - c; d += e; e = f - e; f += g; g = k - g; k += 1; nop(); }
    v[0] = a; v[1] = b; v[2] = c; v[3] = d; v[4] = e; v[5] = f; v[6] = g; v[7] = k;
}
struct Dtor(T, size_t N) { T[N] v; ~this() { } }
struct Plain(T, size_t N) { T[N] v; }
pragma(inline, false) T[N] series(T, size_t N)(int k)
{
    T[N] r;
    foreach (i, ref x; r) x = cast(T)(k + i * 3);
    return r;
}
pragma(inline, false) Plain!(T, N) splain(T, size_t N)(T* p) { Plain!(T, N) r; r.v = *cast(T[N]*) p; nop(); return r; }
T[N] twos(T, size_t N)() { T[N] r = 2; return r; }
T first(T, size_t N)(T[N] a, int i) { return a[i % N]; }
void copyTo(S)(S* d, S* s) { *d = *s; }
void digestFields(S)(ref const S s)
{
    foreach (ref m; s.tupleof)
    {
        static if (is(typeof(m[0]))) digest(*cast(typeof(cast() m[0])[m.length]*) &m);
        else digest(*cast(typeof(cast() m)[1]*) &m);
    }
}
S exchange(S)(ref S t, S x) { auto y = t; t = x; return y; }
pragma(inline, false) void see(S)(ref const S s) { digestFields(s); }
pragma(inline, false) void seeValue(S)(S s) { digestFields(s); }
pragma(inline, false) S made(S)(int k)
{
    S s;
    foreach (i, ref m; s.tupleof)
    {
        static if (is(typeof(m[0]))) { foreach (j, ref x; m) x = cast(typeof(x))(k + i * 7 + j); }
        else m = cast(typeof(m))(k + i * 7);
    }
    return s;
}
struct Holder(S) { S t; S swap(S x) { auto y = t; t = x; return y; } }"""

# fields of structs of at most 32 bytes, most of them of one or two registers
FIELDS = ['byte', 'short', 'int', 'float', 'float', 'long', 'double', 'double', 'float[2]', 'double[2]', 'short[2]', 'int[2]']
SIZES = {'byte': 1, 'short': 2, 'int': 4, 'float': 4, 'long': 8, 'double': 8}


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.types = self.r.sample(TYPES, self.r.randint(2, 4))
        self.n = 0
        self.funcs = []
        self.structs = []

    def name(self, prefix):
        self.n += 1
        return prefix + str(self.n)

    def value(self, t, vals):
        """An expression of type t from the values in reach"""
        r = self.r
        own = [v for v, vt in vals if vt == t]
        a = r.choice(own) if own and r.random() < 0.9 else str(r.randint(0, 9))
        if r.random() < 0.4:
            return 'cast(%s) %s' % (t, a)
        b = r.choice(own) if own and r.random() < 0.6 else str(r.randint(1, 100))
        op = r.choice('+-*' if t in ('float', 'double') else '+-*&|^')
        if t in ('int', 'uint', 'long', 'ulong') and r.random() < 0.15:
            return 'cast(%s)(cast(%s) %s %s %d)' % (t, t, a, r.choice(['<<', '>>']), r.randint(0, 31))
        return 'cast(%s)(%s %s %s)' % (t, a, op, b)

    def place(self, t):
        """(pointer, offset): 12 elements can be read or written from there"""
        return self.r.choice(self.ptrs[t]), self.r.choice([0, 0, 1, 2, 3, 4, 5, 8])

    def order(self, n):
        k = list(range(n))
        if self.r.random() < 0.2:
            self.r.shuffle(k)
        return k

    def load(self, vals, out, pad):
        t = self.r.choice(self.types)
        p, o = self.place(t)
        n = self.r.choice([2, 2, 3, 4, 4, 8])
        names = [self.name('x') for _ in range(n)]
        out.append(pad + 'const ' + ', '.join('%s = %s[%d]' % (names[i], p, o + i) for i in self.order(n)) + ';')
        vals.extend((x, t) for x in names)

    def store(self, vals, out, pad):
        r = self.r
        groups = {}
        for v, t in vals:
            groups.setdefault(t, []).append(v)
        t = r.choice(sorted(groups)) if groups else r.choice(self.types)
        if t not in self.types:
            t = r.choice(self.types)
        p, o = self.place(t)
        n = r.choice([2, 2, 3, 4, 4, 8])
        own = groups.get(t, [])
        kind = r.randrange(3)
        if kind < 2 and len(own) >= n:
            # neighbours that were loaded together, as they are or all changed the same way
            at = r.randrange(len(own) - n + 1)
            op, c = r.choice(['', '+', '-', '*']), r.randint(1, 9)
            src = ['cast(%s)(%s %s %d)' % (t, v, op, c) if op and kind else v for v in own[at:at + n]]
        else:
            src = [self.value(t, vals) for _ in range(n)]
        for i in self.order(n):
            out.append('%s%s[%d] = %s;' % (pad, p, o + i, src[i]))

    def call(self, out, pad):
        r = self.r
        k = r.random()
        if k < 0.4 or not self.funcs:
            out.append(pad + 'nop();')
        elif k < 0.75:
            out.append('%sbusy(v, %d);' % (pad, r.randint(1, 3)))
        else:
            name, types = r.choice(self.funcs)
            if all(t in self.types for t in types):
                args = ['%s, %s' % tuple(r.choice(self.ptrs[t]) for _ in range(2)) for t in types]
                out.append('%sif (fuel-- > 0) %s(%s, v, n, !k);' % (pad, name, ', '.join(args)))
            else:
                out.append(pad + 'busy(v, 2);')

    def small(self, vals, out, pad):
        """Small arrays and structs of odd sizes"""
        r = self.r
        t = r.choice(self.types)
        n = r.choice([1, 2, 3, 3, 4, 5, 6, 7])
        # one side is another global array, as these copies must not overlap
        (p, o), (q, u) = self.place(t), ('b%s.ptr' % t, r.randint(0, 9))
        if r.random() < 0.3:
            (p, o), (q, u) = (q, u), (p, o)
        i = '%s, %d' % (t, n)
        at = '*cast(%s[%d]*)(%s + %d)' % (t, n, p, o)
        src = ['*cast(%s[%d]*)(%s + %d)' % (t, n, q, u), 'series!(%s)(%d)' % (i, r.randint(0, 50)), 'twos!(%s)()' % i,
               'splain!(%s)(%s + %d).v' % (i, q, u)]
        cond = r.choice(['k', 'n > %d' % r.randint(0, 9), 'v[0] < v[1]'])
        kind = r.randrange(5)
        if kind == 0:
            out.append('%s%s = %s;' % (pad, at, r.choice(src)))
        elif kind == 1:
            out.append('%s%s = %s ? %s : %s;' % (pad, at, cond, r.choice(src), r.choice(src)))
        elif kind == 2:
            s = r.choice(['Dtor', 'Plain']) + '!(%s)' % i
            out.append('%scopyTo(cast(%s*)(%s + %d), cast(%s*)(%s + %d));' % (pad, s, p, o, s, q, u))
        else:
            a = self.name('s')
            out.append('%s%s[%d] %s = %s ? %s : %s;' % (pad, t, n, a, cond, r.choice(src), r.choice(src)))
            if kind == 3:
                self.call(out, pad)
            out.append('%s%s = %s;' % (pad, at, a))
            x = self.name('x')
            out.append('%sconst %s = first!(%s)(%s, n);' % (pad, x, i, a))
            vals.append((x, t))

    def loop(self, vals, out, pad):
        r = self.r
        i = self.name('i')
        kind = r.randrange(3)
        if kind == 0:
            # element by element, over arrays that may overlap
            t = r.choice(self.types)
            (p, o), (q, u) = self.place(t), self.place(t)
            e = self.value(t, vals + [('%s[%d + %s]' % (q, u, i), t)] * 3)
            out.append('%sforeach (%s; 0 .. n) %s[%d + %s] = %s;' % (pad, i, p, o, i, e))
            return
        out.append('%sforeach (%s; 0 .. %d)' % (pad, i, r.randint(2, 6)))
        out.append(pad + '{')
        inner = list(vals)
        if kind == 1:
            out.append('%s    if (%s == %d)' % (pad, i, r.randint(0, 4)))
            out.append(pad + '    {')
            self.store(inner, out, pad + '        ')
            out.append(pad + '    }')
        for _ in range(r.randint(1, 3)):
            self.statement(inner, out, pad + '    ', loops=False)
        self.call(out, pad + '    ')
        out.append(pad + '}')

    def statement(self, vals, out, pad, loops=True):
        k = self.r.random()
        if k < 0.3:
            self.load(vals, out, pad)
        elif k < 0.55:
            self.store(vals, out, pad)
        elif k < 0.7:
            self.call(out, pad)
        elif k < 0.85 or not loops:
            self.small(vals, out, pad)
        else:
            self.loop(vals, out, pad)

    def function(self):
        r = self.r
        types = r.sample(self.types, r.randint(1, len(self.types)))
        keep, self.types = self.types, types
        self.ptrs = {t: ['p' + t, 'q' + t] for t in types}
        out, vals = [], []
        self.load(vals, out, '    ')
        for _ in range(r.randint(3, 9)):
            self.statement(vals, out, '    ')
        self.store(vals, out, '    ')
        self.types = keep
        name = 'f%d' % len(self.funcs)
        params = ', '.join('%s* p%s, %s* q%s' % (t, t, t, t) for t in types)
        head = 'pragma(inline, false) ' if r.random() < 0.5 else ''
        self.funcs.append((name, types))
        return '%svoid %s(%s, double* v, int n, bool k)\n{\n%s\n}' % (head, name, params, '\n'.join(out))

    def structure(self):
        """A struct type, or a static array: (declaration, name, [(field, its type)])"""
        r = self.r
        name = 'S%d' % len(self.structs)
        if r.random() < 0.2:
            t, n = r.choice([('float', 2), ('float', 4), ('double', 2), ('long', 2), ('int', 4), ('short', 4)])
            fields = [('v[%d]' % i, t) for i in range(n)]
            return 'struct %s { %s[%d] v; }' % (name, t, n), name, fields
        kinds = [r.choice(FIELDS)] * r.randint(1, 4) if r.random() < 0.5 else [r.choice(FIELDS) for _ in range(r.randint(1, 5))]
        fields, decl, size = [], [], 0
        for i, k in enumerate(kinds):
            t, _, n = k.rstrip(']').partition('[')
            size += SIZES[t] * int(n or 1)
            if size > 32 and i:
                break
            decl.append('%s m%d;' % (k, i))
            fields += [('m%d[%d]' % (i, j), t) for j in range(int(n))] if n else [('m%d' % i, t)]
        return 'struct %s { %s }' % (name, ' '.join(decl)), name, fields

    def mover(self):
        """A function that moves structs of one type between variables and memory"""
        r = self.r
        decl, s, fields = self.structure()
        name = 'g%d' % len(self.structs)
        self.structs.append((name, s))
        local = ['a', 'b', 'c']
        places = local + ['*p', '*q', 'h.t', 'e[n & 1]', 'e[1]']

        def value():
            k = r.randrange(12)
            if k < 7:
                return r.choice(places)
            if k == 7:
                return 'made!%s(n + %d)' % (s, r.randint(0, 40))
            if k == 8:
                return 'h.swap(%s)' % r.choice(places)
            if k == 9:
                return 'exchange(%s, %s)' % (r.choice(places), r.choice(places + ['made!%s(%d)' % (s, r.randint(0, 40))]))
            return '(k ? %s : %s)' % (r.choice(places), r.choice(places))

        def member(of):
            f, t = r.choice(fields)
            x = r.choice(of)
            return ('(%s).%s' % (x, f) if x[0] == '*' else '%s.%s' % (x, f)), t

        def statements(n, pad, nested):
            for _ in range(n):
                k = r.random()
                if k < 0.5:
                    out.append('%s%s = %s;' % (pad, r.choice(places), value()))
                elif k < 0.65:
                    (x, t), (y, _), (z, _) = member(places), member(places), member(places)
                    e = r.choice(['%s + %s' % (y, z), '%s - 1' % y, y, z, str(r.randint(0, 99))])
                    # (a floating point number too large for t has no defined value of that type)
                    out.append('%s%s = cast(%s)%s(%s);' % (pad, x, t, '' if t in ('float', 'double') else ' cast(long)', e))
                elif k < 0.75:
                    out.append('%ssee(%s);' % (pad, r.choice(places)))
                elif k < 0.8:
                    out.append('%sseeValue(%s);' % (pad, value()))
                elif k < 0.85:
                    out.append(pad + 'nop();')
                elif k < 0.9 or nested:
                    x = r.choice(local)
                    d = self.name('d')
                    out.append('%sauto %s = %s; %s = %s; %s = %s;' % (pad, d, x, x, value(), r.choice(places), d))
                else:
                    out.append(pad + r.choice(['if (k)', 'if (n > 3)', 'foreach (i; 0 .. 3)', 'foreach (i; 0 .. n)']))
                    out.append(pad + '{')
                    statements(r.randint(1, 4), pad + '    ', True)
                    out.append(pad + '}')

        out = ['    %s a = *p, b = made!%s(n), c; Holder!%s h; %s[2] e;' % (s, s, s, s)]
        for x, t in fields:
            # (floating point fields start as NaN, whose sign and bits are not defined)
            out.append('    c.%s = h.t.%s = e[0].%s = e[1].%s = %d;' % (x, x, x, x, r.randint(0, 9)))
        statements(r.randint(4, 14), '    ', False)
        for x in r.sample(local, r.randint(0, 3)) + ['h.t', 'e[0]', 'e[1]', '*p', '*q'][r.choice([0, 3]):]:
            out.append('    digestFields(%s);' % x)
        return '%s\n%svoid %s(%s* p, %s* q, int n, bool k)\n{\n%s\n}' % (
            decl, r.choice(['', 'pragma(inline, false) ']), name, s, s, '\n'.join(out))

    def text(self):
        r = self.r
        out = [PRELUDE, '__gshared int fuel;']
        for t in self.types:
            out.append('__gshared %s[%d] g%s; __gshared %s[16] b%s;' % (t, LEN, t, t, t))
        for _ in range(r.randint(2, 5)):
            out.append(self.function())
        for _ in range(r.randint(2, 5)):
            out.append(self.mover())
        out += ['extern(C) int main()', '{', '    double[8] v = 1;']
        for t in self.types:
            out.append('    foreach (i, ref x; g%s) x = cast(%s)(i * %d + 1);' % (t, t, r.randint(1, 40)))
            out.append('    foreach (i, ref x; b%s) x = cast(%s)(i * %d + 3);' % (t, t, r.randint(1, 40)))
        for name, types in self.funcs:
            for _ in range(3):
                args = ', '.join('g%s.ptr + %d, g%s.ptr + %d' % (t, r.randint(0, 40), t, r.randint(0, 40)) for t in types)
                out.append('    fuel = 20; %s(%s, v.ptr, %d, %s);' % (name, args, r.randint(0, 12), r.choice(['true', 'false'])))
                out.append('    ' + ' '.join('digest(g%s); digest(b%s);' % (t, t) for t in self.types) + ' digest(v);')
                out.append('    printf("%s %%llx\\n", H);' % name)
        for name, s in self.structs:
            out.append('    { %s x = made!%s(%d), y = made!%s(%d);' % (s, s, r.randint(0, 20), s, r.randint(0, 20)))
            for args in ['&x, &y, 0, true', '&y, &x, 5, false', '&x, &x, 3, true']:
                out.append('    %s(%s); digestFields(x); digestFields(y); printf("%s %%llx\\n", H);' % (name, args, name))
            out.append('    }')
        out += ['    return 0;', '}']
        return '\n'.join(out).replace('digest(v);', 'foreach (x; v) h(*cast(ulong*) &x);')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    print(Program(ap.parse_args().seed).text())


if __name__ == '__main__':
    main()
