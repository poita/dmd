#!/usr/bin/env python3
# Generates plain (non-template) D game-style code: structs, methods, loops, branches, array code, calls.
import random, sys
N_LINES=int(sys.argv[1]); NMOD=int(sys.argv[2]); out=sys.argv[3]
random.seed(42)
per=N_LINES//NMOD
def func(m,i,ii):
    L=[]
    k=random.randint(0,5)
    callee=lambda: f"f{random.choice(ii)}"
    if k==0:
        L+=[f"int f{i}(int a, int b)","{","    int s = a * 3 + b;",
            "    foreach (j; 0 .. b & 15)","    {","        s += (j ^ a) + (s >> 2);",
            "        if (s & 1)","            s -= j;","        else","            s += b;","    }"]
        if ii: L+=[f"    s += {callee()}(s, a);"]
        ii.append(i)
        L+=["    return s;","}",""]
    elif k==1:
        L+=[f"float f{i}(const(float)[] xs, float k)","{","    float acc = 0;",
            "    for (size_t j = 0; j < xs.length; j++)","    {","        const x = xs[j];",
            "        if (x > k)","            acc += x * k;","        else","            acc -= x / (k + 1.5f);","    }",
            "    return acc * 0.5f;","}",""]
    elif k==2:
        L+=[f"struct S{i}","{","    int x, y;","    float w;","    long id;","",
            "    int area() const","    {","        return x * y;","    }","",
            "    void move(int dx, int dy)","    {","        x += dx;","        y += dy;","        if (x < 0)","            x = 0;","        if (y < 0)","            y = 0;","    }","",
            "    bool hit(ref const S%d o) const"%i,"    {","        return x < o.x + 4 && o.x < x + 4 && y < o.y + 4 && o.y < y + 4;","    }","}",""]
        ii.append(i)
        L+=[f"int f{i}(int a, int b)","{",f"    S{i} s = S{i}(a, b, 1.0f, a + b);","    s.move(b, a);",f"    S{i} t = s;","    t.move(1, 2);","    return s.area() + (s.hit(t) ? 1 : 0);","}",""]
    elif k==3:
        L+=[f"int f{i}(int[] arr, int key)","{","    size_t lo = 0, hi = arr.length;",
            "    while (lo < hi)","    {","        const mid = (lo + hi) / 2;","        if (arr[mid] < key)","            lo = mid + 1;","        else","            hi = mid;","    }",
            "    return cast(int) lo;","}",""]
    elif k==4:
        L+=[f"ulong f{i}(const(ubyte)[] data, ulong seed)","{","    ulong h = seed ^ 0x9E3779B97F4A7C15;",
            "    foreach (b; data)","    {","        h ^= b;","        h *= 0x100000001B3;","        h = (h << 13) | (h >> 51);","    }",
            "    switch (data.length & 3)","    {","    case 0:","        h += 1;","        break;","    case 1:","        h ^= 0xFF;","        break;","    default:","        h *= 31;","        break;","    }",
            "    return h;","}",""]
    else:
        L+=[f"void f{i}(float[] dst, const(float)[] a, const(float)[] b, float t)","{",
            "    const n = dst.length < a.length ? dst.length : a.length;",
            "    foreach (j; 0 .. n)","    {","        const u = a[j];","        const v = j < b.length ? b[j] : 0.0f;","        dst[j] = u + (v - u) * t;","    }","}",""]
    return L
total=0
for m in range(NMOD):
    L=[f"module m{m};","",]
    i=0; ii=[]
    while len(L)<per:
        L+=func(m,i,ii); i+=1
    open(f"{out}/m{m}.d","w").write("\n".join(L)+"\n"); total+=len(L)
print(total)
