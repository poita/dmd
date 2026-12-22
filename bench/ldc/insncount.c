/* QEMU TCG plugin: prints the number of guest instructions a program executes. With arg `hot=N` also lists the N
 * hottest blocks (address, instructions, runs).
 * Build: cc -shared -fPIC -I<qemu>/include/qemu $(pkg-config --cflags glib-2.0) insncount.c -o insncount.so */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <qemu-plugin.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

typedef struct { uint64_t addr, insns, runs; } Block;
static Block *blocks[1 << 16];
static int nblocks, hot;
static uint64_t total;

static int byWeight(const void *a, const void *b)
{
    const Block *x = *(Block *const *)a, *y = *(Block *const *)b;
    uint64_t p = x->insns * x->runs, q = y->insns * y->runs;
    return p < q ? 1 : p > q ? -1 : 0;
}

static void onTb(qemu_plugin_id_t id, struct qemu_plugin_tb *tb)
{
    uint64_t n = qemu_plugin_tb_n_insns(tb);
    qemu_plugin_register_vcpu_tb_exec_inline(tb, QEMU_PLUGIN_INLINE_ADD_U64, &total, n);
    if (hot && nblocks < (1 << 16))
    {
        Block *b = calloc(1, sizeof *b);
        b->addr = qemu_plugin_tb_vaddr(tb);
        b->insns = n;
        blocks[nblocks++] = b;
        qemu_plugin_register_vcpu_tb_exec_inline(tb, QEMU_PLUGIN_INLINE_ADD_U64, &b->runs, 1);
    }
}

static void onExit(qemu_plugin_id_t id, void *p)
{
    fprintf(stderr, "insns %" PRIu64 "\n", total);
    qsort(blocks, nblocks, sizeof *blocks, byWeight);
    for (int i = 0; i < hot && i < nblocks; i++)
        fprintf(stderr, "block %" PRIx64 " insns %" PRIu64 " runs %" PRIu64 "\n", blocks[i]->addr, blocks[i]->insns, blocks[i]->runs);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info, int argc, char **argv)
{
    for (int i = 0; i < argc; i++)
        if (!strncmp(argv[i], "hot=", 4)) hot = atoi(argv[i] + 4);
    qemu_plugin_register_vcpu_tb_trans_cb(id, onTb);
    qemu_plugin_register_atexit_cb(id, onExit, NULL);
    return 0;
}
