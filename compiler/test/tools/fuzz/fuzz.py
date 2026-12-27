#!/usr/bin/env python3
"""Differential fuzzing driver for dmd.

  fuzz.py prog SEEDS   random programs (progfuzz.py) compiled by dmd with each
                       configuration in PROG_CONFIGS, compared with ldc2
  fuzz.py bounds SEEDS programs indexing arrays in and out of bounds
                       (boundsfuzz.py), compiled and compared like prog with
                       the configurations that keep the bounds checks
  fuzz.py wide SEEDS   programs that use more of the language (widefuzz.py)
  fuzz.py block SEEDS  programs that move blocks of memory (blockfuzz.py)
  fuzz.py csmith SEEDS, fuzz.py yarpgen SEEDS
                       C programs of these generators, compiled by dmd as
                       ImportC and compared with the C compiler
  fuzz.py abi SEEDS    calling convention tests (abifuzz.py): objects built by
                       dmd's old and new code generators, without -O, and by
                       the C compiler, linked with each other, compared with
                       the output abifuzz.py computes

With --arm64, wide, block, csmith and yarpgen cross-compile for AArch64 Linux and run
the programs with qemu; the D programs are then -betterC ones.

SEEDS is a number, a range FROM-TO, or a comma separated list of them.

Each failure is written to WORK/fail/ with the commands that show it, and with
--minimize the program is reduced, keeping the failure, to a .min.d next to it.
A summary line per failing seed goes to stdout; the exit status is 1 when any
seed failed.
"""

import argparse
import concurrent.futures
import itertools
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

import cprogs
import reduce

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
DEFAULT_DMD = os.path.join(REPO, 'generated', 'osx' if sys.platform == 'darwin' else 'linux', 'release', '64', 'dmd')

# (name, extra environment, flags) of the dmd compilations of each program;
# DMD_NEWCG only matters with -O, where 0 keeps the old code generator, and
# DMD_KERN is 1 for the kernel code generator with -O, all for it without too
OLD = {'DMD_NEWCG': '0', 'DMD_KERN': '0'}
LIR = {'DMD_NEWCG': '1', 'DMD_KERN': '0'}
KERN = {'DMD_NEWCG': '1', 'DMD_KERN': '1'}
KERN_ALL = {'DMD_NEWCG': '1', 'DMD_KERN': 'all'}
PROG_CONFIGS = [
    ('debug', OLD, []),
    ('inline', OLD, ['-inline']),
    ('O', LIR, ['-O']),
    ('O-oldcg', OLD, ['-O']),
    ('O-kern', KERN, ['-O']),
    ('Oi', LIR, ['-O', '-inline']),
    ('Oir', LIR, ['-O', '-inline', '-release']),
    ('Oir-oldcg', OLD, ['-O', '-inline', '-release']),
    ('Oir-kern', KERN, ['-O', '-inline', '-release']),
    ('Oirb', LIR, ['-O', '-inline', '-release', '-boundscheck=off']),
    ('Oirb-kern', KERN, ['-O', '-inline', '-release', '-boundscheck=off']),
    ('kern', KERN_ALL, []),
]

# the configurations of the modes wide, block, csmith and yarpgen
RELEASE = ['-O', '-inline', '-release', '-boundscheck=on']
WIDE_CONFIGS = [
    ('debug', OLD, []),
    ('Oir-oldcg', OLD, RELEASE),
    ('Oir', LIR, RELEASE),
    ('Oir-kern', KERN, RELEASE),
    ('kern', KERN_ALL, []),
    ('i-kern', KERN_ALL, ['-inline']),
]
WIDE_MODES = ['wide', 'block', 'csmith', 'yarpgen']

# code generators of the D objects of an ABI test: name -> (environment, flags)
ABI_CODEGENS = {
    'debug': (OLD, []),
    'old': (OLD, ['-O']),
    'new': (LIR, ['-O']),
    'newi': (LIR, ['-O', '-inline', '-release']),
    'kern': (KERN, ['-O', '-inline', '-release']),
}

# the functions of druntime that -betterC code calls to fill arrays
HELPERS = """
#define FILL(name, T) T* name(T* p, T v, unsigned long n) { for (unsigned long i = 0; i < n; i++) p[i] = v; return p; }
FILL(_memsetFloat, float) FILL(_memsetDouble, double)
FILL(_memset16, short) FILL(_memset32, int) FILL(_memset64, long)
typedef struct { unsigned long a, b; } Slice;
FILL(_memset128ii, Slice)
void* _memsetn(void* p, char* v, int n, unsigned long size)
{ for (unsigned long i = 0; i < n * size; i++) ((char*) p)[i] = v[i % size]; return p; }
"""

RUN_TIMEOUT = 20
COMPILE_TIMEOUT = 120


def parse_seeds(text):
    seeds = []
    for part in text.split(','):
        if '-' in part:
            a, b = part.split('-')
            seeds.extend(range(int(a), int(b) + 1))
        else:
            seeds.append(int(part))
    return seeds


def run(cmd, env=None, timeout=COMPILE_TIMEOUT, cwd=None):
    """Runs cmd; returns (status, output), status None on timeout"""
    e = dict(os.environ)
    if env:
        e.update(env)
    try:
        p = subprocess.run(cmd, env=e, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout)
        return p.returncode, p.stdout.decode('utf-8', 'replace')
    except subprocess.TimeoutExpired:
        return None, ''


def envtext(env):
    return ' '.join('%s=%s' % kv for kv in sorted(env.items()))


# ------------------------------------------------------------------ programs

class ProgCase:
    """Compiling and running one program with the reference and the dmd configurations"""

    def __init__(self, args, d):
        self.args = args
        self.dir = d
        self.c = args.mode in ('csmith', 'yarpgen')

    def ref(self, srcs, opt=None):
        """(output, None) or (None, error)"""
        exe = os.path.join(self.dir, 'ref')
        if self.c:
            cmd = [self.args.cc, '-w', opt or '-O1', '-fwrapv', '-fno-strict-aliasing', '-o', exe] + srcs + ['-lm']
        elif self.args.mode in ('wide', 'block'):
            cmd = [self.args.ldc, opt or '-O0', '-boundscheck=on', '-of=' + exe] + srcs
            cmd += ['-betterC'] if self.args.arm64 else []
        else:
            cmd = [self.args.ldc, opt or '-O1', '-of=' + exe] + srcs
        st, out = run(cmd, cwd=self.dir)
        if st != 0:
            return None, 'reference compile failed: ' + out[:2000]
        # (some programs of Csmith run for ages)
        st, out = run([exe], timeout=5 if self.c else RUN_TIMEOUT, cwd=self.dir)
        if st != 0:
            return None, 'reference run failed (%s)' % st
        return out, None

    def command(self, srcs, cfg, exe):
        """The commands that compile and link"""
        name, env, flags = cfg
        dmd = [self.args.dmd] + flags
        if self.args.arm64:     # (without what dmd.conf has for x86-64)
            dmd += ['-conf=', '-marm64', '-I' + os.path.join(REPO, 'druntime', 'import')]
        if not self.c and not self.args.arm64:
            return [dmd + ['-of' + exe] + srcs]
        # druntime has functions that -betterC code can still call; there is none for AArch64 Linux
        obj = exe + '.o'
        link = [self.args.dmd, '-of' + exe, obj]
        if self.args.arm64:
            link = [self.args.arm64_cc, '-static', '-o', exe, obj, self.args.helpers, '-lm']
        return [dmd + ['-betterC', '-c', '-of' + obj] + srcs, link]

    def dmd(self, srcs, cfg):
        """(what happened, output): ok, rejected, compiler crash, link failed, timed out, or exit STATUS"""
        exe = os.path.join(self.dir, 'dmd-' + cfg[0])
        for i, cmd in enumerate(self.command(srcs, cfg, exe)):
            st, out = run(cmd, env=cfg[1], cwd=self.dir)
            if st != 0:
                if i:
                    return 'link failed', out[:2000]
                if st is None:
                    return 'compiler timed out', ''
                return 'rejected' if st == 1 and 'compiler bug' not in out else 'compiler crash', out[:4000]
        st, out = run((['qemu-aarch64'] if self.args.arm64 else []) + [exe], timeout=RUN_TIMEOUT, cwd=self.dir)
        if st is None:
            return 'timed out', ''
        return ('ok' if st == 0 else 'exit %d' % st), out

    def failures(self, srcs, configs):
        """[(config, ref output, what happened, dmd output)] of the configurations that differ"""
        ref, err = self.ref(srcs)
        if ref is None:
            return None, err
        bad = []
        for cfg in configs:
            what, out = self.dmd(srcs, cfg)
            if self.c and what == 'rejected':
                return None, 'not accepted by ImportC'
            if what != 'ok' or out != ref:
                bad.append((cfg, ref, what, out))
        return bad, None

    def still_fails(self, srcs, cfg, what):
        """Does a reduced program fail in the same way, and is it still a program that all others agree on?"""
        got, out = self.dmd(srcs, cfg)
        if got != what:
            return False
        ref, err = self.ref(srcs)
        if ref is None or (what == 'ok' and out == ref):
            return False
        if what != 'compiler crash' and cfg[0] != 'debug' and self.dmd(srcs, PROG_CONFIGS[0]) != ('ok', ref):
            return False
        # what is not initialized, or not defined, differs between levels of optimization
        return self.ref(srcs, '-O0' if self.c else '-O2')[0] == ref


def describe(ref, what, out):
    if what == 'ok':
        return first_diff(ref, out)
    if what == 'compiler crash':        # the failed assertion rather than the end of the backtrace
        asserts = [line for line in out.splitlines() if 'Error@' in line]
        if asserts:
            return what + ': ' + asserts[0]
    if what == 'rejected':
        return what + ': ' + ' '.join(out.split('\n')[:3])[:300]
    return what + (': ' + out.strip()[-300:] if out.strip() else '')


def first_diff(a, b):
    al, bl = a.splitlines(), b.splitlines()
    for i, (x, y) in enumerate(zip(al, bl)):
        if x != y:
            return 'line %d: expected %r, got %r' % (i + 1, x, y)
    return 'expected %d lines, got %d: %r' % (len(al), len(bl), b[-300:])


def minimize_prog(args, src, cfg, what, outpath):
    """Reduces the program at src while cfg fails in the same way and the unoptimized dmd build
    still agrees with the reference"""
    work = tempfile.mkdtemp(prefix='fzmin', dir=args.work)
    case = ProgCase(args, work)
    path = os.path.join(work, 'm.d')

    def interesting(text):
        with open(path, 'w') as f:
            f.write(text + '\n')
        return case.still_fails([path], cfg, what)

    with open(src) as f:
        text = f.read()
    if interesting(text):
        # so that a store removed does not leave a value that is not defined
        defined = text.replace(' = void;', ';')
        if defined != text and interesting(defined):
            text = defined
        text = reduce.reduce_program(text, interesting, args.minimize_time)
        with open(outpath, 'w') as f:
            f.write(text + '\n')
    elif args.verbose:
        print('  not reproducible for minimization', file=sys.stderr)
    shutil.rmtree(work, ignore_errors=True)


def minimize_c(args, src, cfg, what, outpath):
    """The same for a C program, with creduce, which runs this file with --still-fails"""
    if not shutil.which('creduce'):
        return
    work = tempfile.mkdtemp(prefix='fzmin', dir=args.work)
    shutil.copy(src, os.path.join(work, 'm.i'))
    script = os.path.join(work, 'test.sh')
    cmd = [sys.executable, os.path.abspath(__file__), args.mode, '0', '--configs', cfg[0], '--still-fails', what,
           '--dmd', args.dmd, '--cc', args.cc, '--arm64-cc', args.arm64_cc, '--work', work]
    with open(script, 'w') as f:
        f.write('#!/bin/sh\n%s%s "$PWD/m.i"\n' % (' '.join(map(shlex.quote, cmd + (['--arm64'] if args.arm64 else []))),
                                                ' --file'))
    os.chmod(script, 0o755)
    # (creduce keeps the smallest program so far in m.i)
    p = subprocess.Popen(['creduce', '--n', '2', script, 'm.i'], cwd=work, start_new_session=True,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        p.wait(args.minimize_time)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
    if os.path.getsize(os.path.join(work, 'm.i')) < os.path.getsize(src):
        shutil.copy(os.path.join(work, 'm.i'), outpath)
    shutil.rmtree(work, ignore_errors=True)


# what a compiler may warn of in a program that is not well defined
C_WARNINGS = re.compile('uninitialized|without return|control reaches|makes (pointer|integer)|incompatible|implicit')


def c_still_fails(args, path):
    """The test of creduce: cheapest checks first, as most of what it tries is not even accepted, and
    sanitizers without optimization, with which gcc takes four times as long for a large program"""
    d = tempfile.mkdtemp(prefix='fzt', dir=args.work)
    try:
        cfg = [c for c in WIDE_CONFIGS if c[0] in args.configs][0]
        case = ProgCase(args, d)
        if case.dmd([path], cfg)[0] != args.still_fails:
            return False
        exe = os.path.join(d, 'san')
        st, out = run([args.cc, '-Wall', '-O0', '-fwrapv', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                       '-o', exe, path, '-lm'])
        if st != 0 or C_WARNINGS.search(out) or run([exe], timeout=RUN_TIMEOUT, cwd=d)[0] != 0:
            return False
        return case.still_fails([path], cfg, args.still_fails)
    finally:
        shutil.rmtree(d, ignore_errors=True)


def make_prog(args, seed, d):
    """Writes the program to the directory d and returns its files"""
    if args.mode in ('csmith', 'yarpgen'):
        return cprogs.make(args.mode, seed, d, args.cc)
    if args.mode == 'wide':
        cmd = ['widefuzz.py', str(seed)] + (['--betterc'] if args.arm64 else [])
    elif args.mode == 'block':
        cmd = ['blockfuzz.py', str(seed)]
    else:
        cmd = ['boundsfuzz.py' if args.mode == 'bounds' else 'progfuzz.py', str(seed), '--size', args.size]
    src = os.path.join(d, 'fz%d.d' % seed)
    st, text = run([sys.executable, os.path.join(HERE, cmd[0])] + cmd[1:])
    with open(src, 'w') as f:
        f.write(text)
    return [src]


def failure_name(args, seed, cfg):
    """The files of a failure without their extension; as this names the module too, it has no hyphens"""
    mode = args.mode + ('_arm64' if args.arm64 else '')
    return os.path.join(args.work, 'fail', '%s_%d_%s' % (mode, seed, cfg[0].replace('-', '_')))


def prog_seed(args, seed):
    d = tempfile.mkdtemp(prefix='fzp%d-' % seed, dir=args.work)
    try:
        srcs = make_prog(args, seed, d)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
        shutil.rmtree(d, ignore_errors=True)
        return ['seed %d: skipped, %s' % (seed, e)], False, True
    case = ProgCase(args, d)
    configs = [c for c in (WIDE_CONFIGS if args.mode in WIDE_MODES else PROG_CONFIGS)
               if not args.configs or c[0] in args.configs]
    if args.mode == 'bounds':
        # the programs rely on the bounds checks
        configs = [c for c in configs if '-boundscheck=off' not in c[2]]
    bad, err = case.failures(srcs, configs)
    msgs = []
    if bad is None:
        if args.mode not in WIDE_MODES or args.verbose:
            msgs.append('seed %d: skipped, %s' % (seed, err.splitlines()[0] if err else ''))
        shutil.rmtree(d, ignore_errors=True)
        return msgs, False, True
    if bad:
        os.makedirs(os.path.join(args.work, 'fail'), exist_ok=True)
        ext = '.i' if case.c else '.d'
        for cfg, ref, what, out in bad:
            base = failure_name(args, seed, cfg)
            with open(base + ext, 'w') as f:        # (the driver of YARPGen declares what the other file defines)
                for src in reversed(srcs):
                    with open(src) as g:
                        f.write(g.read())
            with open(base + '.txt', 'w') as f:
                f.write('%s %s\n' % (envtext(cfg[1]), ' && '.join(' '.join(c) for c in case.command([base + ext], cfg, base))))
                f.write(describe(ref, what, out) + '\n')
            msgs.append('seed %d: %s differs: %s' % (seed, cfg[0], describe(ref, what, out)[:300].replace('\n', ' | ')))
        if args.minimize and next(args.minimizations) < args.minimize_max:
            cfg, ref, what, out = bad[0]
            base = failure_name(args, seed, cfg)
            (minimize_c if case.c else minimize_prog)(args, base + ext, cfg, what, base + '.min' + ext)
    shutil.rmtree(d, ignore_errors=True)
    return msgs, bool(bad), False


# ------------------------------------------------------------------ ABI

def abi_seed(args, seed):
    d = tempfile.mkdtemp(prefix='fza%d-' % seed, dir=args.work)
    st, out = run([sys.executable, os.path.join(HERE, 'abifuzz.py'), str(seed), d])
    if st != 0:
        return ['seed %d: generator failed: %s' % (seed, out[:500])], True, False
    msgs = []
    objs = {}
    for name, (env, flags) in ABI_CODEGENS.items():
        for mod in ('callee', 'caller'):
            obj = os.path.join(d, '%s-%s.o' % (mod, name))
            st, out = run([args.dmd, '-betterC', '-c'] + flags + ['-of' + obj, '-I' + d, os.path.join(d, mod + '.d')],
                          env=env, cwd=d)
            if st != 0:
                msgs.append('seed %d: %s %s compile failed: %s' % (seed, mod, name, out[:500]))
                continue
            objs[(mod, name)] = obj
    for mod in ('callee', 'caller'):
        obj = os.path.join(d, 'c%s.o' % mod)
        st, out = run([args.cc, '-O1', '-c', '-o', obj, os.path.join(d, mod + '.c')], cwd=d)
        if st != 0:
            msgs.append('seed %d: C %s compile failed: %s' % (seed, mod, out[:500]))
            shutil.rmtree(d, ignore_errors=True)
            return msgs, True, False
        objs[(mod, 'c')] = obj
    expect_d = open(os.path.join(d, 'expect_d.txt')).read()
    expect_c = open(os.path.join(d, 'expect_c.txt')).read()
    links = []
    for callee in ABI_CODEGENS:
        for caller in ABI_CODEGENS:
            links.append(('%s->%s' % (caller, callee), [('caller', caller), ('callee', callee), ('callee', 'c')], expect_d))
        links.append(('C->%s' % callee, [('caller', 'c'), ('callee', callee)], expect_c))
    failed = False
    for label, parts, expect in links:
        if any(p not in objs for p in parts):
            failed = True
            continue
        exe = os.path.join(d, 't')
        # dmd links, so that druntime provides the helpers -betterC code can still call
        st, out = run([args.dmd, '-of' + exe] + [objs[p] for p in parts], cwd=d)
        if st != 0:
            msgs.append('seed %d: %s link failed: %s' % (seed, label, out[:500]))
            failed = True
            continue
        st, out = run([exe], timeout=RUN_TIMEOUT, cwd=d)
        if st != 0 or out != expect:
            failed = True
            el, ol = expect.splitlines(), out.splitlines()
            wrong = [e.split()[0] for e, o in zip(el, ol) if e != o]
            msgs.append('seed %d: %s (caller->callee) wrong: %s%s' % (
                seed, label, ' '.join(wrong[:12]), '' if st == 0 else ' exit %s' % st))
    if failed:
        faildir = os.path.join(args.work, 'fail', 'abi-%d' % seed)
        shutil.rmtree(faildir, ignore_errors=True)
        shutil.copytree(d, faildir, ignore=shutil.ignore_patterns('*.o', 't'))
    shutil.rmtree(d, ignore_errors=True)
    return msgs, failed, False


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('mode', choices=['prog', 'bounds', 'abi'] + WIDE_MODES)
    ap.add_argument('seeds')
    ap.add_argument('--dmd', default=os.environ.get('FUZZ_DMD', DEFAULT_DMD))
    ap.add_argument('--ldc', default=os.environ.get('FUZZ_LDC', 'ldc2'))
    ap.add_argument('--cc', default=os.environ.get('FUZZ_CC', 'cc'))
    ap.add_argument('--arm64', action='store_true', help='cross-compile and run with qemu-aarch64')
    ap.add_argument('--arm64-cc', default=os.environ.get('FUZZ_ARM64_CC', 'aarch64-linux-gnu-gcc'))
    ap.add_argument('--work', default=os.path.join(tempfile.gettempdir(), 'dmd-fuzz'))
    ap.add_argument('--jobs', '-j', type=int, default=2)
    ap.add_argument('--size', choices=['small', 'medium', 'large'], default='medium')
    ap.add_argument('--configs', help='comma separated names of the program configurations to run')
    ap.add_argument('--minimize', action='store_true', help='reduce failing programs')
    ap.add_argument('--minimize-time', type=int, default=300, metavar='SECONDS', help='at most, per failing program')
    ap.add_argument('--minimize-max', type=int, default=20, metavar='N', help='reduce only the first N failing programs')
    ap.add_argument('--seconds', type=int, metavar='N', help='start no more seeds after that time')
    ap.add_argument('--still-fails', help=argparse.SUPPRESS)        # for creduce, see minimize_c
    ap.add_argument('--file', help=argparse.SUPPRESS)
    ap.add_argument('--verbose', '-v', action='store_true')
    args = ap.parse_args()
    args.configs = args.configs.split(',') if args.configs else None
    args.work = os.path.abspath(args.work)
    os.makedirs(args.work, exist_ok=True)
    if args.arm64:
        if args.mode not in WIDE_MODES:
            ap.error('--arm64 is for ' + ', '.join(WIDE_MODES))
        args.helpers = os.path.join(args.work, 'helpers-arm64.o')
        src = os.path.join(args.work, 'helpers-arm64.c')
        with open(src, 'w') as f:
            f.write(HELPERS)
        # (creduce runs several of these at a time)
        obj = '%s.%d' % (args.helpers, os.getpid())
        subprocess.run([args.arm64_cc, '-O2', '-c', '-o', obj, src], check=True)
        os.replace(obj, args.helpers)
    if args.still_fails:
        sys.exit(0 if c_still_fails(args, args.file) else 1)
    seeds = parse_seeds(args.seeds)
    fn = abi_seed if args.mode == 'abi' else prog_seed
    args.minimizations = itertools.count()
    t0 = time.time()

    def timed(seed):
        return None if args.seconds and time.time() - t0 > args.seconds else fn(args, seed)

    nrun = nfail = nskip = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(timed, s): s for s in seeds}
        for fut in concurrent.futures.as_completed(futs):
            if fut.result() is None:
                continue
            msgs, failed, skipped = fut.result()
            nrun += 1
            nfail += failed
            nskip += skipped
            for m in msgs:
                print(m, flush=True)
    print('%s: %d seeds, %d skipped, %d failing, %.0fs' % (
        args.mode + (' arm64' if args.arm64 else ''), nrun, nskip, nfail, time.time() - t0), flush=True)
    if len(seeds) >= 10 and nskip == nrun:
        print('nothing was tested: see --verbose', flush=True)
        sys.exit(1)
    sys.exit(1 if nfail else 0)


if __name__ == '__main__':
    main()
