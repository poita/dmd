// Each program in extra-files/kern_codegen runs correctly, unoptimized and when
// optimized by the kernel code generator, and, optimized by it, each of its
// functions named opsN_... is at most N instructions but its return, each
// named loopN_... has at most N instructions in its loop (from where its last
// backward branch goes to that branch), and each named noN_<mnemonic>_... has at
// most N instructions of that mnemonic (bcc: of the conditional branches b.<cond>).
module test.dshell.kern_codegen;

import dshell;
import std.algorithm : canFind, map;
import std.array : array;
import std.conv : to;
import std.file : dirEntries, readText, SpanMode;
import std.path : baseName, stripExtension;
import std.process : execute;
import std.regex : matchAll, matchFirst, regex;
import std.stdio : writeln;
import std.string : lineSplitter, startsWith;

int main()
{
    version (OSX) version (AArch64) enum supported = true;
    static if (!is(typeof(supported)))
        return DISABLED;
    else
    {
        auto env = ["DMD_NEWCG": "1", "DMD_KERN": "1"];
        const dir = shellExpand("$EXTRA_FILES/kern_codegen");
        auto srcs = dirEntries(dir, "*.d", SpanMode.shallow).map!(e => e.name).array;
        int failures;
        foreach (src; srcs)
        {
            const name = src.baseName.stripExtension;
            const exe = OUTPUT_BASE ~ "_" ~ name ~ EXE;
            const obj = OUTPUT_BASE ~ "_" ~ name ~ "_opt" ~ OBJ;
            run("$DMD -m$MODEL -O -inline -release -c -of" ~ obj ~ " " ~ src, stdout, stderr, env);
            run("$DMD -m$MODEL -O -inline -release -of" ~ exe ~ " " ~ src, stdout, stderr, env);
            run(exe);
            run("$DMD -m$MODEL -of" ~ exe ~ " " ~ src, stdout, stderr, env);
            run(exe);

            const dis = execute(["objdump", "-d", "--no-show-raw-insn", obj]);
            assert(dis.status == 0, dis.output);
            string[] seen;
            foreach (m; readText(src).matchAll(regex(`\b(ops(\d+)|loop(\d+)|no(\d+)_([a-z]+))_\w+`)))
            {
                const fn = m.hit;
                if (seen.canFind(fn))
                    continue;
                seen ~= fn;
                const ops = m[2].length != 0, loop = m[3].length != 0;
                const limit = (ops ? m[2] : loop ? m[3] : m[4]).to!uint;
                const mnemonic = m[5];
                const tag = fn.length.to!string ~ fn;
                bool inFn, found;
                uint count;
                ulong[] addrs;      // the function's instructions, by address
                string[] mnems;
                ulong loopFrom, loopTo;
                ulong pool = ulong.max;     // where its literal pool starts: nothing from there on is code
                foreach (line; dis.output.lineSplitter)
                {
                    if (line.length && line[$ - 1] == ':')
                    {
                        inFn = line.canFind(tag);
                        found |= inFn;
                        continue;
                    }
                    if (!inFn)
                        continue;
                    auto ins = line.matchFirst(regex(`^\s*([0-9a-f]+):\s+(\S+)(?:\s+.*?0x([0-9a-f]+) <)?`));
                    if (!ins)
                        continue;
                    const at = ins[1].to!ulong(16);
                    if (at >= pool)
                        continue;
                    addrs ~= at;
                    mnems ~= ins[2];
                    if (ins[2] == "ldr" && ins[3].length && line.matchFirst(regex(`ldr\s+[a-z]\d+, 0x`)))
                    {
                        const lit = ins[3].to!ulong(16);
                        if (lit < pool)
                            pool = lit;
                    }
                    if (ins[2] != "ldr" && ins[3].length && ins[3].to!ulong(16) <= at)
                    {
                        loopFrom = ins[3].to!ulong(16);
                        loopTo = at;
                    }
                }
                foreach (k, at; addrs)
                {
                    if (at >= pool || (mnems[k] == "brk" && at + 4 == pool))   // (the pool's alignment)
                        continue;
                    if (loop ? at >= loopFrom && at <= loopTo : ops ? mnems[k] != "ret" : mnems[k] == mnemonic || (mnemonic == "bcc" && mnems[k].startsWith("b.")))
                        ++count;
                }
                if (loop && loopTo == 0)
                    found = false;
                if (!found || count > limit)
                {
                    writeln(name, ": ", fn, found ? " has " ~ count.to!string ~ (ops ? " instructions" : loop ? " instructions in its loop" : " " ~ mnemonic) : " not found");
                    ++failures;
                }
            }
        }
        return failures ? 1 : 0;
    }
}
