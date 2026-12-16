/*
TEST_OUTPUT:
---
fail_compilation/fail201.d(9): Error: shift by 33 is outside the range `0..31`
---
*/
void main() {
        int c;
        c = c >>> 33;
}
