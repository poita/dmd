// PERMUTE_ARGS: -O
// !x as an arm of ?: tested as if it were x, found by random programs

int printf(const char*, ...);
void abort(void);

_Bool r;
void f1(int c, _Bool b) { r = !((_Bool)(c ? (int)(!b) : 3)); }
void f2(int c, signed char b) { r = !((_Bool)(((_Bool)c) ? (int)(!((_Bool)b)) : 3)); }
void f3(int c, signed char b) { r = !((_Bool)(c ? (int)(!b) : 3)); }
void f4(int c, int b) { r = !(c ? !b : 3); }
void f5(int c, int b) { r = (_Bool)(c ? !b : 3); }
int f6(int c, int b) { int t = c ? !b : 3; return t; }
void f7(int c, int b) { r = !(_Bool)(c ? b : 3); }
void f8(int c, int b) { r = !(_Bool)(c ? !b : b); }
void f9(int c, double b) { r = !(c ? !b : 3); }
void f10(int c, int a, int b) { r = !(c ? !(a < b) : 3); }

void check(int a, int b, int line)
{
    if (a != b)
    {
        printf("fuzz_notarm.c(%d) fails\n", line);
        abort();
    }
}

int main()
{
    int i;
    for (i = 0; i < 2; i++)
    {
        int b = i * 105;
        f1(1, b); check(r, i, __LINE__);
        f2(1, b); check(r, i, __LINE__);
        f3(1, b); check(r, i, __LINE__);
        f4(1, b); check(r, i, __LINE__);
        f4(0, b); check(r, 0, __LINE__);
        f5(1, b); check(r, !i, __LINE__);
        check(f6(1, b), !i, __LINE__);
        f7(1, b); check(r, !i, __LINE__);
        f8(1, b); check(r, i, __LINE__);
        f8(0, b); check(r, !i, __LINE__);
        f9(1, b); check(r, i, __LINE__);
        f10(1, -b, 0); check(r, i, __LINE__);
    }
    return 0;
}
