/// bytecode interpreter: dense switch in a loop, virtual register file
import bench;
nothrow @nogc:
enum Op : ubyte { loadi, add, sub, mul, and, xor, shr, addi, jlt, jne, jmp, load, store, halt }
struct Ins { Op op; ubyte a, b, c; int imm; }
immutable Ins[] prog = [
    Ins(Op.loadi, 0, 0, 0, 0), Ins(Op.loadi, 1, 0, 0, 300_000), Ins(Op.loadi, 2, 0, 0, 1), Ins(Op.loadi, 3, 0, 0, 0),
    Ins(Op.loadi, 7, 0, 0, 1103515245), Ins(Op.loadi, 8, 0, 0, 63),
    Ins(Op.mul, 2, 2, 7), Ins(Op.addi, 2, 2, 0, 12345), Ins(Op.shr, 4, 2, 0, 16), Ins(Op.and, 5, 4, 8),
    Ins(Op.load, 6, 5), Ins(Op.add, 6, 6, 4), Ins(Op.store, 6, 5), Ins(Op.xor, 3, 3, 6),
    Ins(Op.and, 9, 3, 8), Ins(Op.jlt, 0, 9, 8, 17), Ins(Op.sub, 3, 3, 2), Ins(Op.addi, 0, 0, 0, 1), Ins(Op.jlt, 0, 0, 1, 6),
    Ins(Op.halt)];
extern(C) void setup() {}
long run(const Ins[] code) @safe
{
    long[16] r; long[64] mem; size_t pc;
    for (;;)
    {
        const i = code[pc++];
        final switch (i.op)
        {
            case Op.loadi: r[i.a & 15] = i.imm; break;
            case Op.add: r[i.a & 15] = r[i.b & 15] + r[i.c & 15]; break;
            case Op.sub: r[i.a & 15] = r[i.b & 15] - r[i.c & 15]; break;
            case Op.mul: r[i.a & 15] = cast(int)(r[i.b & 15] * r[i.c & 15]); break;
            case Op.and: r[i.a & 15] = r[i.b & 15] & r[i.c & 15]; break;
            case Op.xor: r[i.a & 15] = r[i.b & 15] ^ r[i.c & 15]; break;
            case Op.shr: r[i.a & 15] = r[i.b & 15] >> i.imm; break;
            case Op.addi: r[i.a & 15] = r[i.b & 15] + i.imm; break;
            case Op.jlt: if (r[i.b & 15] < r[i.c & 15]) pc = i.imm; break;
            case Op.jne: if (r[i.b & 15] != r[i.c & 15]) pc = i.imm; break;
            case Op.jmp: pc = i.imm; break;
            case Op.load: r[i.a & 15] = mem[r[i.b & 15] & 63]; break;
            case Op.store: mem[r[i.b & 15] & 63] = r[i.a & 15]; break;
            case Op.halt: return r[3];
        }
    }
}
extern(C) ulong kernel() { return run(prog); }
