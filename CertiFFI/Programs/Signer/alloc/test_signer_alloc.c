/* SPDX-License-Identifier: Apache-2.0
 * Standalone unit tests for signer_alloc.c (D2899 Design A bump arena).
 */
#include <assert.h>
#include <errno.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "signer_alloc.h"

extern void *lean_alloc_small_object_core(unsigned sz);
extern void *mi_malloc(size_t size);
extern void mi_free(void *ptr);
extern void mi_free_size(void *ptr, size_t size);
extern void *mi_new_n(size_t count, size_t size);
extern void lean_mi_theap_cache_init(void);
extern void *memalign(size_t alignment, size_t size);
extern void *valloc(size_t size);
extern void *pvalloc(size_t size);
extern size_t malloc_usable_size(void *ptr);

static jmp_buf oom_jmp;
static int oom_expect = 0;

_Noreturn void lean_internal_panic_out_of_memory(void)
{
    if (!oom_expect) {
        fprintf(stderr, "UNEXPECTED OOM\n");
        abort();
    }
    longjmp(oom_jmp, 1);
}

int main(void)
{
    /* 1. Startup allocation + seal mark */
    lean_mi_theap_cache_init();
    unsigned char *startup = (unsigned char *)malloc(64);
    assert(startup != NULL);
    assert(((uintptr_t)startup & 15u) == 0);
    memset(startup, 0xA5, 64);

    signer_arena_seal_mark();
    const uintptr_t mark = signer_arena_mark;
    assert(mark == 64);

    /* 2. Lean small object header + all 9 measured signer size classes */
    const unsigned classes[] = {16, 24, 32, 40, 56, 64, 72, 88, 224};
    uintptr_t prev_end = (uintptr_t)(signer_arena + mark);
    for (size_t i = 0; i < sizeof(classes) / sizeof(classes[0]); i++) {
        unsigned sz = classes[i];
        unsigned char *obj = (unsigned char *)lean_alloc_small_object_core(sz);
        assert((uintptr_t)obj == prev_end);
        assert(((uintptr_t)obj & 15u) == 0);
        /* Verify 8-byte lean_object header: m_rc=0, m_cs_sz=sz, m_other=0, m_tag=0 */
        int32_t rc;
        uint16_t cs_sz;
        uint8_t other, tag;
        memcpy(&rc, obj, 4);
        memcpy(&cs_sz, obj + 4, 2);
        memcpy(&other, obj + 6, 1);
        memcpy(&tag, obj + 7, 1);
        assert(rc == 0 && cs_sz == sz && other == 0 && tag == 0);
        memset(obj + 8, 0x5A, sz - 8);
        mi_free(obj);
        mi_free_size(obj, sz);
        prev_end += (sz + 15u) & ~15u;
    }

    /* 3. C ABI: calloc, realloc, aligned_alloc, memalign, posix_memalign, valloc, pvalloc */
    unsigned char *z = (unsigned char *)calloc(10, 16);
    assert(z != NULL);
    for (int i = 0; i < 160; i++)
        assert(z[i] == 0);
    for (int i = 0; i < 32; i++)
        z[i] = (unsigned char)(i + 1);

    /* Grow 16B -> 64B immediately after allocation (MED-1 non-overlap check) */
    unsigned char *tiny = (unsigned char *)malloc(16);
    assert(tiny != NULL);
    for (int i = 0; i < 16; i++)
        tiny[i] = (unsigned char)(0x80 + i);
    const uintptr_t tiny_addr = (uintptr_t)tiny;
    unsigned char *grown = (unsigned char *)realloc(tiny, 64);
    assert(grown != NULL && (uintptr_t)grown >= tiny_addr + 16);
    for (int i = 0; i < 16; i++)
        assert(grown[i] == (unsigned char)(0x80 + i));

    unsigned char *r = (unsigned char *)realloc(z, 64);
    assert(r != NULL);
    for (int i = 0; i < 32; i++)
        assert(r[i] == (unsigned char)(i + 1));
    assert(realloc(r, 0) == NULL);
    volatile size_t big = SIZE_MAX;
    assert(calloc(big, 2) == NULL);

    errno = 0;
    assert(aligned_alloc(3, 32) == NULL && errno == EINVAL);
    void *a64 = aligned_alloc(64, 32);
    assert(a64 != NULL && ((uintptr_t)a64 & 63u) == 0);
    void *a128 = memalign(128, 16);
    assert(a128 != NULL && ((uintptr_t)a128 & 127u) == 0);
    void *pm = NULL;
    assert(posix_memalign(&pm, 3, 16) == EINVAL);
    assert(posix_memalign(&pm, 256, 48) == 0 && pm != NULL && ((uintptr_t)pm & 255u) == 0);
    void *vp = valloc(16);
    assert(vp != NULL && ((uintptr_t)vp & 4095u) == 0);
    void *pvp = pvalloc(17);
    assert(pvp != NULL && ((uintptr_t)pvp & 4095u) == 0);
    assert(malloc_usable_size(vp) == 0);
    free(vp);

    /* 4. Scrub + reset: zeroes [mark, old_bump), preserves startup, resets bump = mark */
    const uintptr_t before_scrub = signer_arena_bump;
    assert(before_scrub > mark);
    signer_arena_scrub_reset();
    assert(signer_arena_bump == mark);
    for (int i = 0; i < 64; i++)
        assert(startup[i] == 0xA5);
    for (uintptr_t off = mark; off < before_scrub; off++)
        assert(signer_arena[off] == 0);

    /* 5. OOM / zero-size checks (sz == 0, mi_new_n overflow, exhaustion) */
    oom_expect = 1;
    if (setjmp(oom_jmp) == 0) {
        (void)lean_alloc_small_object_core(0);
        assert(0 && "lean_alloc_small_object_core(0) should panic");
    }
    if (setjmp(oom_jmp) == 0) {
        (void)mi_new_n(SIZE_MAX, 2);
        assert(0 && "mi_new_n overflow should panic");
    }
    signer_arena_bump = SIGNER_ARENA_BYTES - 16;
    assert(lean_alloc_small_object_core(16) != NULL);
    assert(signer_arena_bump == SIGNER_ARENA_BYTES);
    if (setjmp(oom_jmp) == 0) {
        (void)lean_alloc_small_object_core(16);
        assert(0 && "OOM should panic");
    }
    assert(mi_malloc(16) == NULL);
    oom_expect = 0;

    signer_arena_scrub_reset();
    assert(signer_arena_bump == mark);
    printf("test_signer_alloc: ALL PASS (arena=%u B, mark=%lu B)\n",
           (unsigned)SIGNER_ARENA_BYTES, (unsigned long)mark);
    return 0;
}
