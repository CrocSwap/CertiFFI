/* SPDX-License-Identifier: Apache-2.0
 * signer_alloc.h: D2899 static .bss bump-arena allocator interface (Design A).
 */
#ifndef CERTIFFI_SIGNER_ALLOC_H
#define CERTIFFI_SIGNER_ALLOC_H

#include <stddef.h>
#include <stdint.h>

#ifndef SIGNER_ARENA_BYTES
#define SIGNER_ARENA_BYTES (4u * 1024u * 1024u)
#endif

extern unsigned char signer_arena[SIGNER_ARENA_BYTES];
extern uintptr_t signer_arena_bump;
extern uintptr_t signer_arena_mark;

/* Save post-startup watermark before v1_seal. */
void signer_arena_seal_mark(void);

/* Scrub [signer_arena_mark, signer_arena_bump) to zero via memset and reset bump = mark. */
void signer_arena_scrub_reset(void);

#endif /* CERTIFFI_SIGNER_ALLOC_H */
