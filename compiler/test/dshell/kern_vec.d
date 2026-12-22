// The kernel backend (DMD_KERN) vectorises the loops of runnable/kern_vec.d and kern_vec_regs.d, and they still give what they did
module test.dshell.kern_vec;

import dshell;

int main()
{
    version (linux) {} else return DISABLED;
    if (Vars.MODEL != "64")
        return DISABLED;

    static immutable string[][] tests = [
        ["kern_vec", "mix", "conv", "floors", "accum"],
        ["kern_vec_regs", "unary", "ints", "many"],
    ];
    foreach (t; tests)
    {
        const src = "runnable" ~ SEP ~ t[0] ~ ".d", exe = Vars.OUTPUT_BASE ~ SEP ~ t[0] ~ Vars.EXE;
        const logName = Vars.OUTPUT_BASE ~ SEP ~ t[0] ~ ".log";
        auto log = File(logName, "w");
        run("$DMD -m$MODEL -O -boundscheck=off -of" ~ exe ~ " " ~ src, stdout, log, ["DMD_KERN": "1", "DMD_KERN_VECLOG": "1"]);
        log.close();
        run(exe);
        const output = std.file.readText(logName);
        foreach (name; t[1 .. $])
        {
            import std.conv : to;
            if (output.indexOf("KERN vectorised _D" ~ t[0].length.to!string ~ t[0] ~ name.length.to!string ~ name) < 0)
            {
                writefln("%s of %s is not vectorised:\n%s", name, src, output);
                return 1;
            }
        }
    }
    return 0;
}
