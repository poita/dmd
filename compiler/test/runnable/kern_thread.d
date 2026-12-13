// Jump threading through 0/1 merges and folded bool tests (kernel backend).
bool isDigit(char c) { return c >= '0' && c <= '9'; }
bool isAlpha(char c) { return (c | 0x20) >= 'a' && (c | 0x20) <= 'z'; }
bool isIdent(char c) { return isAlpha(c) || isDigit(c) || c == '_'; }

int classify(const(char)[] s)
{
    int n;
    foreach (i, c; s)
    {
        if (isIdent(c) && !(i > 0 && isDigit(s[i - 1])))
            n += 1;
        else if (isDigit(c) || c == '.')
            n += 10;
        else
            n += 100;
    }
    return n;
}

int pick(int a, int b)
{
    bool f = a > b;
    if (a == 3) f = true;
    if (f) return a;
    if (a < b && b != 7) return b;
    return -1;
}

bool between(double x, double lo, double hi) { return x >= lo && x <= hi; }

int floats(double[] xs)
{
    int n;
    foreach (x; xs)
        if (!between(x, 0, 1) && x == x) n++;
    return n;
}

// a dominating x <u 1 (x == 0) says nothing about x == 1
__gshared int hits;
string ta(string s) { hits += 1; return s; }
string tb(string s) { hits += 10; return s; }
bool isSep(char c) { return c == '/'; }
string tilde(string p)
{
    if (p.length < 1 || p[0] != '~')
        return p;
    if (p.length == 1 || isSep(p[1]))
        return ta(p);
    return tb(p);
}

void main()
{
    tilde(""); tilde("x"); tilde("~"); tilde("~/a"); tilde("~bob");
    assert(hits == 12);
    assert(classify("ab1_ 9.x") == 1 + 1 + 1 + 100 + 100 + 1 + 10 + 1);
    assert(classify("a9b") == 1 + 1 + 100);
    assert(pick(5, 2) == 5);
    assert(pick(3, 9) == 3);
    assert(pick(1, 9) == 9);
    assert(pick(1, 7) == -1);
    assert(pick(2, 2) == -1);
    assert(floats([0.5, -1, 2, double.nan, 1, 0]) == 2);
}
