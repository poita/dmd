"""C programs of the generators Csmith and YARPGen, made ready for ImportC"""

import os
import re
import subprocess

# The system headers have much that ImportC does not take, and the programs need next to nothing of them
HEADERS = {
    'float.h': '#define FLT_MAX 3.40282346638528859812e+38F\n#define DBL_MAX 1.79769313486231570815e+308\n',
    'limits.h': '''#define CHAR_BIT 8
#define SCHAR_MIN (-128)
#define SCHAR_MAX 127
#define UCHAR_MAX 255
#define SHRT_MIN (-32768)
#define SHRT_MAX 32767
#define USHRT_MAX 65535
#define INT_MIN (-2147483647-1)
#define INT_MAX 2147483647
#define UINT_MAX 4294967295U
#define LONG_MIN (-9223372036854775807L-1)
#define LONG_MAX 9223372036854775807L
#define LLONG_MIN (-9223372036854775807LL-1)
#define LLONG_MAX 9223372036854775807LL
''',
    'math.h': 'float fabsf(float); double fabs(double); float ldexpf(float, int); double ldexp(double, int);\n',
    'stdint.h': '''typedef signed char int8_t; typedef unsigned char uint8_t; typedef short int16_t; typedef unsigned short uint16_t;
typedef int int32_t; typedef unsigned uint32_t; typedef long int64_t; typedef unsigned long uint64_t;
#define INT8_MIN (-128)
#define INT8_MAX 127
#define UINT8_MAX 255
#define INT16_MIN (-32768)
#define INT16_MAX 32767
#define UINT16_MAX 65535
#define INT32_MIN (-2147483647-1)
#define INT32_MAX 2147483647
#define UINT32_MAX 4294967295U
#define INT64_MIN (-9223372036854775807L-1)
#define INT64_MAX 9223372036854775807L
#define UINT64_MAX 18446744073709551615UL
''',
    'stdio.h': '''#ifndef FUZZ_STDIO
#define FUZZ_STDIO
int printf(const char*, ...); int strcmp(const char*, const char*); void* memset(void*, int, unsigned long);
typedef unsigned long size_t;
#endif
''',
}
EMPTY_HEADERS = ['assert.h', 'inttypes.h', 'signal.h', 'stdarg.h', 'stdlib.h', 'string.h', 'unistd.h']
INCLUDES_STDIO = ['inttypes.h', 'stdlib.h', 'string.h']


def csmith(seed, d):
    subprocess.run([os.environ.get('FUZZ_CSMITH', 'csmith'), '-s', str(seed), '--no-packed-struct', '--no-bitfields',
                    '--max-funcs', str(3 + seed % 8), '-o', 'a.c'], cwd=d, check=True, timeout=60,
                   stdout=subprocess.DEVNULL)
    return ['a.c']


def yarpgen(seed, d):
    subprocess.run([os.environ.get('FUZZ_YARPGEN', 'yarpgen'), '--std=c', '-s', str(seed), '--emit-pragmas=none',
                    '--emit-align-attr=none', '--omp-simd=off', '--max-array-dims=2', '-o', '.'], cwd=d, check=True,
                   timeout=60, stdout=subprocess.DEVNULL)
    # its max and min are GNU statement expressions
    path = os.path.join(d, 'func.c')
    with open(path) as f:
        text = f.read()
    for name, op in ('max', '>'), ('min', '<'):
        text = re.sub(r'#define %s\(a,b\) \\\n[^}]*}\)\n' % name,
                      '#define %s(a,b) ((a) %s (b) ? (a) : (b))\n' % (name, op), text)
    with open(path, 'w') as f:
        f.write(text)
    return ['driver.c', 'func.c']


def make(kind, seed, d, cc):
    """Writes the preprocessed program to the directory d and returns its files"""
    headers = os.path.join(d, 'include')
    os.makedirs(headers, exist_ok=True)
    for name in EMPTY_HEADERS:
        with open(os.path.join(headers, name), 'w') as f:
            f.write('#include <stdio.h>\n' if name in INCLUDES_STDIO else '')
    for name, text in HEADERS.items():
        with open(os.path.join(headers, name), 'w') as f:
            f.write(text)
    out = []
    for c in csmith(seed, d) if kind == 'csmith' else yarpgen(seed, d):
        i = os.path.join(d, c[:-2] + '.i')
        subprocess.run([cc, '-E', '-P', '-nostdinc', '-I' + headers, '-I/usr/include/csmith',
                        os.path.join(d, c), '-o', i], check=True, timeout=60)
        out.append(i)
    return out
