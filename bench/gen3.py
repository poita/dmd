#!/usr/bin/env python3
# Same plain program in C and Go, mirroring gen.py's shapes (same seed -> same sequence of function kinds).
import random, sys
N_LINES=int(sys.argv[1]); NMOD=int(sys.argv[2]); lang=sys.argv[3]; out=sys.argv[4]
random.seed(42)
per=N_LINES//NMOD
def cfunc(m,i,ii):
    k=random.randint(0,5); p=f"m{m}_"
    L=[]
    if k==0:
        L+=[f"int {p}f{i}(int a, int b)","{","    int s = a * 3 + b;",
            "    for (int j = 0; j < (b & 15); j++)","    {","        s += (j ^ a) + (s >> 2);",
            "        if (s & 1)","            s -= j;","        else","            s += b;","    }"]
        if ii: L+=[f"    s += {p}f{random.choice(ii)}(s, a);"]
        ii.append(i)
        L+=["    return s;","}",""]
    elif k==1:
        L+=[f"float {p}f{i}(const float* xs, size_t n, float k)","{","    float acc = 0;",
            "    for (size_t j = 0; j < n; j++)","    {","        const float x = xs[j];",
            "        if (x > k)","            acc += x * k;","        else","            acc -= x / (k + 1.5f);","    }",
            "    return acc * 0.5f;","}",""]
    elif k==2:
        S=f"{p}S{i}"
        L+=[f"typedef struct {S}","{","    int x, y;","    float w;","    long id;",f"}} {S};","",
            f"static int {S}_area(const {S}* s)","{","    return s->x * s->y;","}","",
            f"static void {S}_move({S}* s, int dx, int dy)","{","    s->x += dx;","    s->y += dy;","    if (s->x < 0)","        s->x = 0;","    if (s->y < 0)","        s->y = 0;","}","",
            f"static int {S}_hit(const {S}* s, const {S}* o)","{","    return s->x < o->x + 4 && o->x < s->x + 4 && s->y < o->y + 4 && o->y < s->y + 4;","}",""]
        ii.append(i)
        L+=[f"int {p}f{i}(int a, int b)","{",f"    {S} s = {{a, b, 1.0f, a + b}};",f"    {S}_move(&s, b, a);",f"    {S} t = s;",f"    {S}_move(&t, 1, 2);",f"    return {S}_area(&s) + ({S}_hit(&s, &t) ? 1 : 0);","}",""]
    elif k==3:
        L+=[f"int {p}f{i}(const int* arr, size_t n, int key)","{","    size_t lo = 0, hi = n;",
            "    while (lo < hi)","    {","        const size_t mid = (lo + hi) / 2;","        if (arr[mid] < key)","            lo = mid + 1;","        else","            hi = mid;","    }",
            "    return (int) lo;","}",""]
    elif k==4:
        L+=[f"unsigned long {p}f{i}(const unsigned char* data, size_t n, unsigned long seed)","{","    unsigned long h = seed ^ 0x9E3779B97F4A7C15UL;",
            "    for (size_t j = 0; j < n; j++)","    {","        h ^= data[j];","        h *= 0x100000001B3UL;","        h = (h << 13) | (h >> 51);","    }",
            "    switch (n & 3)","    {","    case 0:","        h += 1;","        break;","    case 1:","        h ^= 0xFF;","        break;","    default:","        h *= 31;","        break;","    }",
            "    return h;","}",""]
    else:
        L+=[f"void {p}f{i}(float* dst, size_t nd, const float* a, size_t na, const float* b, size_t nb, float t)","{",
            "    const size_t n = nd < na ? nd : na;",
            "    for (size_t j = 0; j < n; j++)","    {","        const float u = a[j];","        const float v = j < nb ? b[j] : 0.0f;","        dst[j] = u + (v - u) * t;","    }","}",""]
    return L
def gofunc(m,i,ii):
    k=random.randint(0,5); p=f"M{m}"
    L=[]
    if k==0:
        L+=[f"func {p}F{i}(a int32, b int32) int32 {{","\ts := a*3 + b",
            "\tfor j := int32(0); j < (b & 15); j++ {","\t\ts += (j ^ a) + (s >> 2)",
            "\t\tif s&1 != 0 {","\t\t\ts -= j","\t\t} else {","\t\t\ts += b","\t\t}","\t}"]
        if ii: L+=[f"\ts += {p}F{random.choice(ii)}(s, a)"]
        ii.append(i)
        L+=["\treturn s","}","","",""]
    elif k==1:
        L+=[f"func {p}F{i}(xs []float32, k float32) float32 {{","\tvar acc float32 = 0",
            "\tfor j := 0; j < len(xs); j++ {","\t\tx := xs[j]",
            "\t\tif x > k {","\t\t\tacc += x * k","\t\t} else {","\t\t\tacc -= x / (k + 1.5)","\t\t}","\t}",
            "\treturn acc * 0.5","}","","",""]
    elif k==2:
        S=f"{p}S{i}"
        L+=[f"type {S} struct {{","\tx, y int32","\tw    float32","\tid   int64","}","",
            f"func (s *{S}) area() int32 {{","\treturn s.x * s.y","}","","",
            f"func (s *{S}) move(dx int32, dy int32) {{","\ts.x += dx","\ts.y += dy","\tif s.x < 0 {","\t\ts.x = 0","\t}","\tif s.y < 0 {","\t\ts.y = 0","\t}","}","",
            f"func (s *{S}) hit(o *{S}) bool {{","\treturn s.x < o.x+4 && o.x < s.x+4 && s.y < o.y+4 && o.y < s.y+4","}","","",""]
        ii.append(i)
        L+=[f"func {p}F{i}(a int32, b int32) int32 {{",f"\ts := {S}{{a, b, 1.0, int64(a + b)}}","\ts.move(b, a)","\tt := s","\tt.move(1, 2)","\tr := s.area()","\tif s.hit(&t) {","\t\tr++","\t}","\treturn r","}",""]
    elif k==3:
        L+=[f"func {p}F{i}(arr []int32, key int32) int32 {{","\tlo, hi := 0, len(arr)",
            "\tfor lo < hi {","\t\tmid := (lo + hi) / 2","\t\tif arr[mid] < key {","\t\t\tlo = mid + 1","\t\t} else {","\t\t\thi = mid","\t\t}","\t}",
            "\treturn int32(lo)","}","","",""]
    elif k==4:
        L+=[f"func {p}F{i}(data []byte, seed uint64) uint64 {{","\th := seed ^ 0x9E3779B97F4A7C15",
            "\tfor _, b := range data {","\t\th ^= uint64(b)","\t\th *= 0x100000001B3","\t\th = (h << 13) | (h >> 51)","\t}",
            "\tswitch len(data) & 3 {","\tcase 0:","\t\th += 1","\tcase 1:","\t\th ^= 0xFF","\tdefault:","\t\th *= 31","\t}",
            "\treturn h","}","","","","","","","",""]
    else:
        L+=[f"func {p}F{i}(dst []float32, a []float32, b []float32, t float32) {{",
            "\tn := len(dst)","\tif len(a) < n {","\t\tn = len(a)","\t}",
            "\tfor j := 0; j < n; j++ {","\t\tu := a[j]","\t\tvar v float32 = 0","\t\tif j < len(b) {","\t\t\tv = b[j]","\t\t}","\t\tdst[j] = u + (v-u)*t","\t}","}",""]
    return L
total=0
for m in range(NMOD):
    if lang=='c': L=["#include <stddef.h>",""]
    else: L=["package main",""]
    i=0; ii=[]
    while len(L)<per:
        L+=(cfunc if lang=='c' else gofunc)(m,i,ii); i+=1
    open(f"{out}/m{m}.{'c' if lang=='c' else 'go'}","w").write("\n".join(L)+"\n"); total+=len(L)
if lang=='go':
    open(f"{out}/main.go","w").write("package main\n\nfunc main() {}\n"); open(f"{out}/go.mod","w").write("module synth\n\ngo 1.22\n")
print(total)
