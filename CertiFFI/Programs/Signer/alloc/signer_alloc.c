/* SPDX-License-Identifier: Apache-2.0
 * signer_alloc.c: D2899 static .bss bump-arena allocator for the v2 signer
 * (Design A in D2887-allocator-scope.md).
 *
 * Replaces v2_pool.o + mimalloc-v2.o + malloc-override.o in the static-PIE
 * signer link so zero mimalloc code is pulled from libleanrt.a.
 *
 * Properties:
 *  - Single page-aligned static .bss array (default 4 MiB, locked by
 *    mlockall(MCL_CURRENT) before v1_seal). Zero syscalls during signing.
 *  - Single-threaded (enforced by v1_seal seccomp filter blocking clone/clone3).
 *  - lean_alloc_small_object_core is pure straight-line (<= 25 A64 instructions):
 *    no loops, no TLS mrs tpidr_el0, no atomics, no SIMD, no cold path.
 *  - mi_free / mi_free_size / free are 1-instruction no-ops (ret).
 *  - signer_arena_seal_mark() saves the post-startup watermark;
 *    signer_arena_scrub_reset() zeroes [mark, bump) via certified memset and
 *    resets bump = mark.
 */
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "signer_alloc.h"

#ifndef SIGNER_ARENA_BYTES
#define SIGNER_ARENA_BYTES (4u * 1024u * 1024u)
#endif

_Static_assert(SIGNER_ARENA_BYTES > 0 && (SIGNER_ARENA_BYTES % 4096u) == 0,
               "SIGNER_ARENA_BYTES must be a positive multiple of 4096");

extern _Noreturn void lean_internal_panic_out_of_memory(void);

/* Static page-aligned .bss arena + bump/mark cursors. */
__attribute__((aligned(4096), used))
unsigned char signer_arena[SIGNER_ARENA_BYTES];

__attribute__((used))
uintptr_t signer_arena_bump;

__attribute__((used))
uintptr_t signer_arena_mark;

/* Exact 16-byte TLS symbol expected by libleanrt.a(alloc.cpp.o). */
typedef struct {
    uint64_t heartbeat;
    void *theap;
} lean_tls_t;

__attribute__((used))
_Thread_local lean_tls_t lean_g_tls;

void lean_mi_theap_cache_init(void) {}

static inline void *bump_alloc(size_t size, size_t align)
{
    if (size == 0)
        size = 16;
    const size_t mask = align - 1;
    if (size > SIZE_MAX - 15u)
        return NULL;
    const size_t n = (size + 15u) & ~(size_t)15u;
    const uintptr_t cur = signer_arena_bump;
    if (cur > SIGNER_ARENA_BYTES)
        return NULL;
    const uintptr_t rem = ((uintptr_t)signer_arena + cur) & mask;
    const uintptr_t pad = rem ? (align - rem) : 0;
    if (pad > SIGNER_ARENA_BYTES - cur)
        return NULL;
    const uintptr_t start = cur + pad;
    if (n > SIGNER_ARENA_BYTES - start)
        return NULL;
    signer_arena_bump = start + n;
    return signer_arena + start;
}

/* Lean 4.35 small-object allocator: pure straight-line, initializes 8-byte
 * lean_object header (m_rc=0, m_cs_sz=sz, m_other=0, m_tag=0) in one store. */
void *lean_alloc_small_object_core(unsigned sz)
{
    if (__builtin_expect(sz == 0, 0))
        lean_internal_panic_out_of_memory();
    const size_t n = ((size_t)sz + 15u) & ~(size_t)15u;
    const uintptr_t cur = signer_arena_bump;
    if (__builtin_expect(cur > SIGNER_ARENA_BYTES || n > SIGNER_ARENA_BYTES - cur, 0))
        lean_internal_panic_out_of_memory();
    signer_arena_bump = cur + n;
    unsigned char *p = signer_arena + cur;
    __asm__ volatile("" : "+r"(p));
    *(uint64_t *)(void *)p = ((uint64_t)(uint16_t)sz) << 32;
    return p;
}

void *mi_malloc(size_t size)
{
    return bump_alloc(size, 16);
}

void mi_free(void *ptr)
{
    (void)ptr;
}

void mi_free_size(void *ptr, size_t size)
{
    (void)ptr;
    (void)size;
}

void *mi_new_n(size_t count, size_t size)
{
    if (size != 0 && count > SIZE_MAX / size)
        lean_internal_panic_out_of_memory();
    void *const p = bump_alloc(count * size, 16);
    if (__builtin_expect(p == NULL, 0))
        lean_internal_panic_out_of_memory();
    return p;
}

/* C allocation ABI */
void *malloc(size_t size)
{
    return bump_alloc(size, 16);
}

void free(void *ptr)
{
    (void)ptr;
}

void *calloc(size_t nmemb, size_t size)
{
    if (size != 0 && nmemb > SIZE_MAX / size)
        return NULL;
    /* Arena is static .bss zero-filled and scrubbed on reset. */
    return bump_alloc(nmemb * size, 16);
}

void *realloc(void *ptr, size_t size)
{
    if (ptr == NULL)
        return bump_alloc(size, 16);
    if (size == 0)
        return NULL;
    const uintptr_t old_bump = signer_arena_bump;
    void *const q = bump_alloc(size, 16);
    if (q == NULL)
        return NULL;
    const uintptr_t p = (uintptr_t)ptr;
    const uintptr_t base = (uintptr_t)signer_arena;
    const uintptr_t end = base + (old_bump <= SIGNER_ARENA_BYTES
                                  ? old_bump : SIGNER_ARENA_BYTES);
    if (p >= base && p < end) {
        const size_t avail = (size_t)(end - p);
        memcpy(q, ptr, size < avail ? size : avail);
    }
    return q;
}

void *aligned_alloc(size_t alignment, size_t size)
{
    if (alignment == 0 || (alignment & (alignment - 1)) != 0) {
        errno = EINVAL;
        return NULL;
    }
    return bump_alloc(size, alignment < 16 ? 16 : alignment);
}

void *memalign(size_t alignment, size_t size)
{
    return aligned_alloc(alignment, size);
}

int posix_memalign(void **memptr, size_t alignment, size_t size)
{
    if (alignment < sizeof(void *) || (alignment & (alignment - 1)) != 0)
        return EINVAL;
    void *const p = bump_alloc(size, alignment < 16 ? 16 : alignment);
    if (p == NULL)
        return ENOMEM;
    *memptr = p;
    return 0;
}

void *valloc(size_t size)
{
    return bump_alloc(size, 4096);
}

void *pvalloc(size_t size)
{
    if (size > SIZE_MAX - 4095u)
        return NULL;
    return bump_alloc((size + 4095u) & ~(size_t)4095u, 4096);
}

size_t malloc_usable_size(void *ptr)
{
    (void)ptr;
    return 0;
}

void signer_arena_seal_mark(void)
{
    signer_arena_mark = signer_arena_bump;
}

void signer_arena_scrub_reset(void)
{
    uintptr_t mark = signer_arena_mark;
    uintptr_t cur = signer_arena_bump;
    if (cur > SIGNER_ARENA_BYTES)
        cur = SIGNER_ARENA_BYTES;
    if (mark < cur) {
        memset(signer_arena + mark, 0, cur - mark);
        __asm__ volatile("" : : "r"(signer_arena + mark) : "memory");
    }
    signer_arena_bump = mark;
}
