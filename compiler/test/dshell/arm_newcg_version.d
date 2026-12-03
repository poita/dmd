// The programs in extra-files/arm_newcg_version print the same output built
// without optimization and built by the new AArch64 code generator with -O,
// with loop versioning and vectorization on and off; and the loops of their
// functions named ver... are versioned and vectorized.
module test.dshell.arm_newcg_version;

import dshell;
import std.algorithm : canFind, map;
import std.array : array;
import std.file : dirEntries, readText, SpanMode;
import std.path : baseName, stripExtension;
import std.process : execute;
import std.regex : matchAll, regex;
import std.stdio : File, writeln;
import std.string : lineSplitter;

int main()
{
    version (AArch64) {} else return DISABLED;

    const dir = shellExpand("$EXTRA_FILES/arm_newcg_version");
    auto srcs = dirEntries(dir, "*.d", SpanMode.shallow).map!(e => e.name).array;
    int failures;
    foreach (src; srcs)
    {
        const name = src.baseName.stripExtension;
        string output(string flags, string[string] env, string log = null)
        {
            const exe = OUTPUT_BASE ~ "_" ~ name ~ EXE;
            if (log)
            {
                auto f = File(log, "w");
                run("$DMD -m$MODEL " ~ flags ~ " -of" ~ exe ~ " " ~ src, stdout, f, env);
            }
            else
                run("$DMD -m$MODEL " ~ flags ~ " -of" ~ exe ~ " " ~ src, stdout, stderr, env);
            auto r = execute([exe]);
            if (r.status != 0)
            {
                writeln(name, " (", flags, " ", env, "): exit ", r.status, "\n", r.output);
                ++failures;
            }
            return r.output;
        }
        string[string] none;
        const expected = output("-release", none);
        const log = OUTPUT_BASE ~ "_" ~ name ~ ".log";
        const opt = "-O -inline -release";
        const got = output(opt, ["DMD_NEWCG": "1", "DMD_NEWCG_VERSION": "1", "DMD_NEWCG_LOOPVEC": "1"], log);
        const text = readText(src);
        const logText = readText(log);
        // the functions named ver..., by the names their mangled names end in
        foreach (m; text.matchAll(regex(`\bver[A-Z]\w*`)))
        {
            import std.conv : to;
            const tag = m.hit.length.to!string ~ m.hit;
            foreach (what; ["newcg-version: versioned", "newcg-loopvec: vectorized"])
            {
                bool found;
                foreach (line; logText.lineSplitter)
                    if (line.canFind(what) && line.canFind(tag))
                        found = true;
                if (!found)
                {
                    writeln(name, ": ", m.hit, " not ", what["newcg-".length .. $]);
                    ++failures;
                }
            }
        }
        foreach (variant; [["DMD_NEWCG": "1"], ["DMD_NEWCG": "1", "DMD_NEWCG_NOVERSION": "1"],
                ["DMD_NEWCG": "1", "DMD_NEWCG_NOLOOPVEC": "1"]])
        {
            const o = variant.length == 1 ? got : output(opt, variant);
            if (o != expected)
            {
                writeln(name, " ", variant, ": ", o, " but without optimization ", expected);
                ++failures;
            }
        }
    }
    return failures ? 1 : 0;
}
