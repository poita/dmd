// REQUIRED_ARGS: -O -release -i=std.digest
/* The kernel's inliner splits a block at each call it expands; the memory epoch of a later
 * call of that block has to move with it (SHA-224 went wrong with straight-line blocks merged).
 */
import std.digest.sha;

void main()
{
    static immutable ubyte[28] want = [
        0x23, 0x09, 0x7d, 0x22, 0x34, 0x05, 0xd8, 0x22, 0x86, 0x42, 0xa4, 0x77, 0xbd, 0xa2,
        0x55, 0xb3, 0x2a, 0xad, 0xbc, 0xe4, 0xbd, 0xa0, 0xb3, 0xf7, 0xe3, 0x6c, 0x9d, 0xa7];
    if (sha224Of("abc") != want)
        assert(0);     // (kept under -release)
}
