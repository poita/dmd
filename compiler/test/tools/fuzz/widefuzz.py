#!/usr/bin/env python3
"""Random D programs that use much of the language, for differential testing.

Where progfuzz.py keeps to exact arithmetic and functions that only read
globals, these programs have side effects, exceptions, scope guards, closures
and nested functions, classes and interfaces, structs with postblits and
destructors, slices, inexact floating point and long parameter lists. Two
things are left out because compilers may, or do, differ: an assignment whose
right side calls a function that can change the index on the left, and a
comparison whose right side has a call that can change its left side.

The program prints a running digest after each call from main.

Usage: widefuzz.py SEED [--betterc] > prog.d
"""

import argparse
import random

INTS = ["byte", "ubyte", "short", "ushort", "int", "uint", "long", "ulong"]
FLOATS = ["float", "double"]
BITS = dict(byte=8, ubyte=8, short=16, ushort=16, int=32, uint=32, long=64, ulong=64)

PRELUDE = """import core.stdc.stdio;
__gshared ulong H = 14695981039346656037UL; __gshared int fuel; __gshared int live;
void h(ulong x) { H = (H ^ x) * 0x100000001B3UL; H ^= H >> 29; }
void hd(double x) { h(x != x ? 1 : *cast(ulong*) &x); }
int toI(double x) { return x > -1e9 && x < 1e9 ? cast(int) x : 7; }
T gen(T)(T a, T b) { static if (is(T == float) || is(T == double)) return a * 2 - b; else return cast(T) (a < b ? b - a : a ^ b); }
__gshared int[16] ga; __gshared long[8] gl; __gshared double[8] gd;"""

# what needs druntime
CLASSES = """class E1 : Exception { long v; this(long v) { super("e1"); this.v = v; } }
class E2 : E1 { this(long v) { super(v); } }
interface I { long im(int x); }
class A : I
{
    int a = 3; long b;
    long vm(long x) { return x + a; }
    long im(int x) { b += x; return b ^ a; }
    final int fm(int x) { return a = a * 5 + x; }
}
class B : A
{
    double q = 2.5;
    override long vm(long x) { q += x & 3; return x * 3 - toI(q); }
    override long im(int x) { return super.im(x + 1) - 1; }
}"""


def is_float(t):
    return t in FLOATS


class Program:
    def __init__(self, seed, betterc):
        self.r = random.Random(seed)
        self.betterc = betterc
        self.structs = []       # (name, [(field, type)], (array field, type, length) or None, has a destructor)
        self.globals = []       # (name, type)
        self.funcs = []         # (name, return type, [(val|ref|struct|slice, type or index of the struct)])
        self.out = [PRELUDE]
        if not betterc:
            self.out.append(CLASSES)

    def pick(self, *x):
        return self.r.choice(x)

    def make_struct(self, k):
        r = self.r
        family = self.pick(INTS, INTS + FLOATS, ["float"], ["double"], ["int", "float"], ["long"], ["ubyte", "short"])
        fields = [("m%d" % i, r.choice(family)) for i in range(r.randint(1, 5))]
        array = ("z", self.pick("int", "ubyte", "float", "long"), self.pick(2, 3, 4, 8)) if r.random() < 0.3 else None
        dtor = r.random() < 0.3
        self.structs.append(("S%d" % k, fields, array, dtor))
        t0 = fields[0][1]
        o = ["struct S%d" % k, "{"]
        o += ["    %s %s;" % (t, n) for n, t in fields]
        if array:
            o.append("    %s[%d] z;" % (array[1], array[2]))
        if dtor:
            o.append("    this(this) { live++; h(m0 != m0 ? 0 : cast(ulong) toI(m0)); }")
            o.append("    ~this() { live--; h(cast(ulong) toI(m0) + 3); }")
        terms = [n if is_float(t0) or not is_float(t) else "toI(%s)" % n for n, t in fields]
        o.append("    %s sum() const { return cast(%s) (%s); }" % (t0, t0, " + ".join(terms)))
        o.append("}")
        o.append("S%d mk%d(int x)" % (k, k))
        o.append("{")
        o.append("    S%d s = void;" % k)
        o += ["    s.%s = cast(%s) (x * %d + %d);" % (n, t, r.randint(1, 9), r.randint(-9, 9)) for n, t in fields]
        if array:
            o.append("    foreach (i, ref y; s.z) y = cast(%s) (x + i);" % array[1])
        if dtor:
            o.append("    live++;")
        o += ["    return s;", "}"]
        self.out += o

    def make_function(self, i):
        r = self.r
        f = Function(self)
        f.ret = self.pick(*INTS, *FLOATS, "long", "int")
        params, sig = [], []
        for j in range(self.pick(0, 1, 2, 3, 4, 6, 9, 12)):
            x = r.random()
            n = "p%d" % j
            if x < 0.8:
                t = self.pick(*INTS, *FLOATS)
                params.append(("val" if x < 0.7 else "ref", t))
                sig.append("%s%s %s" % ("" if x < 0.7 else "ref ", t, n))
                f.vars.append((n, t))
            elif x < 0.93:
                k = r.randrange(len(self.structs))
                params.append(("struct", k))
                sig.append("S%d %s" % (k, n))
                f.structs.append((n, k))
            else:
                t = self.pick("int", "long", "double")
                params.append(("slice", t))
                sig.append("%s[] %s" % (t, n))
                f.arrays.append((n, t, n + ".length"))
        for _ in range(r.randint(2, 6)):
            f.stmt(self.pick(1, 2, 3))
        result = f.ret_value()
        prefix = self.pick("", "", "pragma(inline, false) ", "extern(C) ")
        self.out.append("%s%s f%d(%s)" % (prefix, f.ret, i, ", ".join(sig)))
        self.out += ["{", "    if (++fuel > 3000) return cast(%s) 1;" % f.ret]
        self.out += f.lines
        self.out += ["    return %s;" % result, "}"]
        self.funcs.append(("f%d" % i, f.ret, params))

    def make_main(self):
        r = self.r
        o = self.out
        o += ["extern(C) int main()" if self.betterc else "int main()", "{",
              "    foreach (i, ref x; ga) x = cast(int) i * 77 - 300;",
              "    foreach (i, ref x; gl) x = i * 123456789L;",
              "    foreach (i, ref x; gd) x = i * 1.5 - 3;",
              "    foreach (int it; 0 .. 4)", "    {"]
        for name, _, params in self.funcs:
            args = []
            o += ["        {", "            fuel = 0;"]
            for j, (mode, t) in enumerate(params):
                if mode == "val":
                    args.append("cast(%s) (it * %d + %d)" % (t, r.randint(-50, 99), r.randint(-5, 300)))
                elif mode == "ref":
                    o.append("            %s r%d = cast(%s) (it + %d);" % (t, j, t, j))
                    args.append("r%d" % j)
                elif mode == "struct":
                    args.append("mk%d(it * %d)" % (t, r.randint(1, 50)))
                else:
                    args.append({"int": "ga", "long": "gl", "double": "gd"}[t] + "[]")
            call = "{ const r = %s(%s); hd(cast(double) r); }" % (name, ", ".join(args))
            if not self.betterc:
                call = "try " + call + " catch (E1 e) h(e.v); catch (Exception e) h(5);"
            o.append("            " + call)
            o += ["            hd(cast(double) r%d);" % j for j, (mode, _) in enumerate(params) if mode == "ref"]
            o += ['            printf("%s %%d %%llx %%d\\n", it, H, live);' % name, "        }"]
        o.append("    }")
        o += ["    %s(%s);" % ("hd" if is_float(t) else "h", n) for n, t in self.globals]
        o += ["    foreach (x; ga) h(x);", "    foreach (x; gl) h(x);", "    foreach (x; gd) hd(x);",
              '    printf("end %llx\\n", H);', "    return 0;", "}"]

    def make(self):
        r = self.r
        for k in range(r.randint(2, 4)):
            self.make_struct(k)
        for i in range(5):
            t = self.pick(*INTS, *FLOATS)
            self.globals.append(("g%d" % i, t))
            self.out.append("__gshared %s g%d = %d;" % (t, i, r.randint(0, 100)))
        for i in range(self.pick(1, 1, 2, 3, 5)):
            self.make_function(i)
        self.make_main()
        return "\n".join(self.out)


class Function:
    """The body of a function while it is made"""

    def __init__(self, prog):
        self.prog = prog
        self.r = prog.r
        self.betterc = prog.betterc
        self.pick = prog.pick
        self.lines = []
        self.indent = 1
        self.count = 0          # names made
        self.ret = None
        # in scope: (name, type), (name, type, length), (name, index of the struct), names
        self.vars = []
        self.arrays = [("ga", "int", "16"), ("gl", "long", "8"), ("gd", "double", "8")]
        self.structs = []
        self.objects = []
        self.nested_funcs = []
        self.readonly = set()   # loop counters
        self.loop = 0           # loops that break and continue can leave
        self.cleanup = 0        # in how many finally blocks and scope guards
        self.nested = 0         # in how many nested functions
        self.pure = False       # no calls that can change something

    def chance(self, p):
        return self.r.random() < p

    def emit(self, x):
        """One line of the body"""
        self.lines.append("    " * self.indent + x)

    def name(self, p):
        self.count += 1
        return f"{p}{self.count}"

    def cast(self, e, f, t):
        """The expression e of type f as a t"""
        if f == t:
            return e
        if is_float(f) and not is_float(t):
            return f"cast({t}) toI({e})"
        return f"cast({t}) ({e})"

    def literal(self, t):
        if is_float(t):
            return self.r.choice(["0.0", "1.0", "-1.5", "0.25", "3.0", "1e6", "-7.75", "100.0"]) + (
                "f" if t == "float" else ""
            )
        b = BITS[t]
        edges = [0, 1, 2, 3, -1, 5, 7, 8, 15, 16, 31, 100, 127, 255, 256, 2 ** (b - 1) - 1, 2 ** (b - 1), 2**b - 1]
        x = self.r.choice(edges + [self.r.getrandbits(b)]) % 2**b
        if t[0] != "u" and x >= 2 ** (b - 1):
            x -= 2**b
        return f"cast({t}) " + (
            "long.min"
            if x == -(2**63)
            else f"{x}UL" if t == "ulong" else f"{x}L" if t == "long" or x > 2**31 - 1 else f"({x})"
        )

    def element(self, e, n):
        """An element of the array e of n elements"""
        return f"{e}[cast(size_t) {self.atom(self.pick('int','uint','long','ubyte'))} % {n}]"

    def atom(self, t):
        """A literal or something that is read"""
        c = []
        r = self.r.random()
        if r < 0.17:
            return self.literal(t)
        for n, tt in self.vars + self.vars + self.prog.globals:
            c.append((n, tt, n))
        for n, tt, ln in self.arrays:
            c.append((n, tt, None, ln))
        for n, st in self.structs:
            for f, tt in self.prog.structs[st][1]:
                c.append((f"{n}.{f}", tt, 1))
        same = [x for x in c if x[1] == t]
        x = self.r.choice(same if same and self.chance(0.7) else c)
        e = x[0]
        if x[2] is None:
            e = f"{e}[cast(size_t) {self.r.choice([v for v,tt in self.vars if not is_float(tt)] or ['1'])} % {x[3]}]"
        return self.cast(e, x[1], t) if x[1] == t else "(" + self.cast(e, x[1], t) + ")"

    def cond(self, d):
        r = self.r.random()
        if r < 0.15 and d > 0:
            return f"({self.cond(d-1)} {self.pick('&&','||')} {self.cond(d-1)})"
        if r < 0.2 and d > 0:
            return f"!({self.cond(d-1)})"
        # (LDC reads the left operand of a comparison after calls in the right one)
        o, self.pure = self.pure, True
        t = self.pick(*INTS, "int", "int", *FLOATS)
        e = f"{self.expr(t,d-1)} {self.pick('<','>','<=','>=','==','!=')} {self.expr(t,d-1)}"
        self.pure = o
        return e

    def call(self, t):
        """A call of a function generated before, or None"""
        if self.pure or not self.prog.funcs:
            return None
        f = self.r.choice(self.prog.funcs)
        a = []
        for m, tt in f[2]:
            if m == "ref":
                c = [n for n, x in self.vars if x == tt and n not in self.readonly]
                if not c:
                    return None
                a.append(self.r.choice(c))
            elif m == "struct":
                c = [n for n, x in self.structs if x == tt]
                a.append(self.r.choice(c) if c else f"mk{tt}({self.atom('int')})")
            elif m == "slice":
                c = [(n, l) for n, x, l in self.arrays if x == tt]
                n, l = self.r.choice(c)
                a.append(f"{n}[0 .. $]" if self.chance(0.6) else f"{n}[cast(size_t) {self.atom('uint')} % 2 .. $]")
            else:
                a.append(self.expr(tt, 1))
        return self.cast(f"{f[0]}({', '.join(a)})", f[1], t)

    def expr(self, t, d):
        """An expression of type t, nested d deep"""
        if d <= 0 or self.chance(0.15):
            return self.atom(t)
        r = self.r.random()
        if r < 0.1:
            return f"({self.cond(d)} ? {self.expr(t,d-1)} : {self.expr(t,d-1)})"
        if r < 0.2:
            u = self.pick(*INTS, *FLOATS)
            return "(" + self.cast(self.expr(u, d - 1), u, t) + ")"
        if r < 0.3:
            c = self.call(t)
            if c:
                return "(" + c + ")"
        if r < 0.36 and self.nested_funcs and not self.pure:
            n = self.r.choice(self.nested_funcs)
            return "(" + self.cast(f"{n}({self.expr('int',d-1)})", "long", t) + ")"
        if r < 0.42 and self.objects and not self.pure:
            n = self.r.choice(self.objects)
            return "(" + self.cast(f"{n}.{self.pick('vm','vm','im','fm')}({self.expr('int',d-1)})", "long", t) + ")"
        if r < 0.46 and self.structs:
            n, k = self.r.choice(self.structs)
            return "(" + self.cast(f"{n}.sum()", self.prog.structs[k][1][0][1], t) + ")"
        if r < 0.5:
            return f"gen!({t})({self.expr(t,d-1)}, {self.atom(t)})"
        if is_float(t):
            return (
                f"({self.expr(t,d-1)} {self.pick('+','-','*','+','*','/')} {self.expr(t,d-1)})"
                if self.chance(0.9)
                else f"(-({self.expr(t,d-1)}))"
            )
        a = self.expr(t, d - 1)
        q = self.r.random()
        if q < 0.12:
            e = f"{a} {self.pick('/','%')} (({self.expr(t,d-1)} & 7) + 1)"
        elif q < 0.2:
            e = f"{a} {self.pick('/','%')} cast({t}) {self.r.choice([1,2,3,5,7,8,10,16,100])}"
        elif q < 0.34:
            e = (
                f"{a} {self.pick('<<','>>','>>>')} ({self.expr('int',d-1)} & {63 if BITS[t] == 64 else 31})"
                if self.chance(0.5)
                else f"{a} {self.pick('<<','>>','>>>')} {self.r.randint(0,max(7,BITS[t]-1))}"
            )
        elif q < 0.42:
            e = f"{self.pick('-','~')}({a})"
        else:
            e = f"{a} {self.pick('+','-','*','&','|','^','+','-')} {self.expr(t,d-1)}"
        return f"(cast({t}) ({e}))"

    def lvalue(self):
        """(what can be assigned to, its type)"""
        c = [(n, t) for n, t in self.vars if n not in self.readonly] * 3 + self.prog.globals
        for n, t, ln in self.arrays:
            c.append((self.element(n, ln), t))
        for n, k in self.structs:
            if self.chance(0.5):
                c += [(f"{n}.{f}", t) for f, t in self.prog.structs[k][1]]
        for n in self.objects:
            c.append((n + ".a", "int"))
        return self.r.choice(c)

    def block(self, d, extra=()):
        """Statements in braces; extra: the variables they see besides"""
        self.emit("{")
        self.indent += 1
        save = [list(x) for x in (self.vars, self.arrays, self.structs, self.objects, self.nested_funcs)]
        self.vars += extra
        for _ in range(self.r.randint(1, 4)):
            self.stmt(d - 1)
        self.vars, self.arrays, self.structs, self.objects, self.nested_funcs = save
        self.indent -= 1
        self.emit("}")

    def stmt(self, d):
        r = self.r.random()
        if self.betterc and (0.84 <= r < 0.935 or 0.975 <= r < 0.99):
            r = 0.1
        if self.cleanup and 0.84 <= r < 0.91:
            r = 0.1
        if r < 0.3 or d <= 0:
            # the order of a call on the right and an index on the left is not defined
            self.pure = self.chance(0.5)
            n, t = self.lvalue()
            if self.chance(0.6) if self.pure else '[' not in n and '.' not in n:
                self.emit(f"{n} = {self.expr(t,3)};")
            elif not self.pure:
                self.emit(f"{{ const {t} t_ = {self.expr(t,3)}; {n} {'=' if self.chance(.5) or is_float(t) else '^='} t_; }}")
            elif is_float(t):
                self.emit(f"{n} {self.pick('+=','-=','*=')} {self.expr(t,2)};")
            else:
                self.emit(f"{n} {self.pick('+=','-=','^=','|=','&=')} {self.expr(t,2)};" if self.chance(0.7) else f"{n}{self.pick('++','--')};")
            self.pure = False
        elif r < 0.42:
            t = self.pick(*INTS, *FLOATS)
            n = self.name("v")
            self.emit(f"{t} {n} = {self.expr(t,3)};")
            self.vars.append((n, t))
        elif r < 0.47:
            k = self.r.randrange(len(self.prog.structs))
            n = self.name("s")
            self.emit(
                f"S{k} {n} = "
                + (
                    self.r.choice([a for a, b in self.structs if b == k])
                    if self.chance(0.5) and any(b == k for a, b in self.structs)
                    else f"mk{k}({self.expr('int',2)})"
                )
                + ";"
            )
            self.structs.append((n, k))
        elif r < 0.5 and self.structs:
            n, k = self.r.choice(self.structs)
            self.emit(f"{n} = " + self.r.choice([a for a, b in self.structs if b == k] + [f"mk{k}({self.expr('int',1)})"]) + ";")
        elif r < 0.54:
            t = self.pick("int", "long", "double", "float", "ubyte", "short")
            k = self.r.choice([2, 3, 4, 5, 8, 16])
            n = self.name("a")
            if self.betterc or self.chance(0.5):
                self.emit(f"{t}[{k}] {n}; foreach (i, ref x; {n}) x = cast({t}) (i * {self.r.randint(1,9)});")
            else:
                self.emit(f"auto {n} = new {t}[{k}]; {n}[] = {self.literal(t)};")
            self.arrays.append((n, t, str(k)))
        elif r < 0.57:
            x = self.r.choice(self.arrays)
            if self.chance(0.5):
                self.emit(f"{x[0]}[] {self.pick('=','+=') } {self.atom(x[1])};")
            else:
                self.emit(f"foreach (x; {x[0]}[]) " + (f"hd(x);" if is_float(x[1]) else "h(x);"))
        elif r < 0.68:
            self.emit(f"if ({self.cond(2)})")
            self.block(d)
            if self.chance(0.5):
                self.emit("else")
                self.block(d)
        elif r < 0.77:
            n = self.name("i")
            t = self.pick("int", "uint", "size_t", "long", "ubyte")
            k = self.r.choice([1, 2, 3, 4, 7, 8, 16, 17])
            self.readonly.add(n)
            tt = "ulong" if t == "size_t" else t
            self.emit(
                self.pick(
                    f"foreach ({t} {n}; 0 .. {k})",
                    f"for ({t} {n} = 0; {n} < {k}; {n}++)",
                    f"foreach_reverse ({t} {n}; 0 .. {k})",
                )
            )
            self.loop += 1
            self.block(d, [(n, tt)])
            self.loop -= 1
        elif r < 0.79 and self.loop and not self.cleanup:
            self.emit(f"if ({self.cond(1)}) {self.pick('break','continue')};")
        elif r < 0.84:
            t = self.pick("int", "ubyte", "long", "short")
            self.emit(f"switch ({self.expr(t,2)})")
            self.emit("{")
            used = set()
            for _ in range(self.r.randint(1, 6)):
                x = self.r.choice([self.r.randint(0, 10), self.r.randint(0, 100)])
                if x in used:
                    continue
                used.add(x)
                self.emit(f"case {x}:")
                self.block(d)
                self.emit("break;")
            self.emit("default:")
            self.block(d)
            self.emit("}")
        elif r < 0.91:
            self.emit("try")
            self.block(d)
            q = self.r.random()
            if q < 0.75:
                n = self.name("e")
                self.emit(f"catch ({self.pick('E1','E1','E2','Exception')} {n})")
                self.emit("{")
                self.indent += 1
                self.emit(f"h({n}.msg.length);")
                self.block(d)
                self.indent -= 1
                self.emit("}")
            if q > 0.55:
                self.cleanup += 1
                ol, self.loop = self.loop, 0
                self.emit("finally")
                self.block(d)
                self.cleanup -= 1
                self.loop = ol
        elif r < 0.935:
            if self.cleanup == 0:
                self.emit(f"if ({self.cond(1)}) throw new {self.pick('E1','E2')}({self.expr('long',1)});")
        elif r < 0.955 and not self.cleanup:
            self.cleanup += 1
            ol, self.loop = self.loop, 0
            self.pure = True        # (as for assignments)
            n, t = self.lvalue()
            self.emit(f"scope ({'exit' if self.betterc else self.pick('exit','failure','success')}) {n} = {self.expr(t,1)};")
            self.pure = False
            self.cleanup -= 1
            self.loop = ol
        elif r < 0.975 and self.nested < 2:
            n = self.name("d")
            self.nested += 1
            fin, lp = self.cleanup, self.loop
            self.cleanup = self.loop = 0
            closure = not self.betterc and self.chance(0.5)
            self.emit(f"long delegate(int) {n} = (int {n}_)" if closure else f"long {n}(int {n}_)")
            self.emit("{")
            self.indent += 1
            self.emit("if (++fuel > 3000) return 1;")
            sv = [list(x) for x in (self.vars, self.arrays, self.structs, self.objects, self.nested_funcs)]
            self.vars.append((n + "_", "int"))
            for _ in range(self.r.randint(1, 3)):
                self.stmt(min(d - 1, 1))
            self.emit(f"return {self.expr('long',2)};")
            self.vars, self.arrays, self.structs, self.objects, self.nested_funcs = sv
            self.indent -= 1
            self.emit("};" if closure else "}")
            self.cleanup, self.loop = fin, lp
            self.nested -= 1
            self.nested_funcs.append(n)
        elif r < 0.99:
            n = self.name("c")
            self.emit(f"A {n} = {self.pick('new A','new B',f'{self.cond(1)} ? new A : new B')};")
            self.objects.append(n)
        elif not self.cleanup and not self.nested:
            self.emit(f"if ({self.cond(1)}) return {self.ret_value()};")
        else:
            self.emit("h(1);")

    def ret_value(self):
        return self.expr(self.ret, 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("seed", type=int)
    ap.add_argument("--betterc", action="store_true", help="only what works with -betterC")
    args = ap.parse_args()
    print(Program(args.seed, args.betterc).make())


if __name__ == "__main__":
    main()
