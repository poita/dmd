/*
REQUIRED_ARGS: -O -boundscheck=off
*/

/* Array operations go through druntime's vector loops, which pass the result
 * of each vector operation to __simd_sto as void16. With -O and no bounds
 * checks the optimizer folds the temporary away, retyping the operation as
 * void16: the AArch64 code generator then used byte lanes (mul.16b for float4
 * and int4 multiplies) instead of the operands' lanes.
 */

void scale(float[] a, float s) { a[] *= s; }
void addv(float[] a, const float[] b) { a[] += b[]; }
void negd(double[] a, const double[] b) { a[] = -b[]; }
void mixd(double[] a, const double[] b, double s) { a[] = b[] * s + a[]; }
void divf(float[] a, float s) { a[] = a[] / s; }
void subi(int[] a, const int[] b) { a[] -= b[]; }
void muli(int[] a, int s) { a[] *= s; }

void main()
{
    float[9] f = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    scale(f[], 2);
    foreach (i, x; f) assert(x == 2 * (i + 1));
    float[9] g = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    addv(f[], g[]);
    foreach (i, x; f) assert(x == 3 * (i + 1));
    divf(f[], 3);
    foreach (i, x; f) assert(x == i + 1);

    double[5] d = 0, e = [1, 2, 3, 4, 5];
    negd(d[], e[]);
    foreach (i, x; d) assert(x == -cast(double)(i + 1));
    mixd(d[], e[], 3);
    foreach (i, x; d) assert(x == 2 * (i + 1));

    int[9] a = [10, 20, 30, 40, 50, 60, 70, 80, 90];
    int[9] b = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    subi(a[], b[]);
    foreach (i, x; a) assert(x == 9 * (i + 1));
    muli(a[], 1000);
    foreach (i, x; a) assert(x == 9000 * (i + 1));
}
