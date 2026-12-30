/* SPDX-License-Identifier: Apache-2.0 */
/* A program that brings its own allocator, as three pointers in a struct. `resize` gives a text another size: through `alloc` for the first block, `renew` for a block that is there already, `release` for n = 0.
   Built with gcc 13.3.0 for AArch64:
   gcc $F -DSTART -c resize.c -o START.o; gcc $F -DRESIZE -c resize.c -o RESIZE.o; gcc -static-pie -nostdlib -Wl,--build-id=none -o resize.elf START.o RESIZE.o
   F="-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-tree-vectorize -fno-stack-protector -fPIE -fvisibility=hidden -mbranch-protection=none -fno-optimize-sibling-calls" */
typedef unsigned long size_t;
struct pool { void *(*alloc)(struct pool *, size_t); void *(*renew)(struct pool *, void *, size_t); void (*release)(struct pool *, void *); };
struct holder { unsigned char *text; size_t size; };
#define OWN __attribute__((noinline, used))
#ifdef RESIZE
/* A text with room for n bytes; what fits of the old one stays. 1, or 0 and nothing has changed. n = 0 gives the block back. */
OWN int resize(struct holder *h, struct pool *p, size_t n) {
  unsigned char *old = h->text, *b = 0;
  if (n == 0) { if (old) p->release(p, old); }
  else {
    b = old ? p->renew(p, old, n) : p->alloc(p, n);
    if (!b) return 0;
  }
  h->text = b;
  h->size = n;
  return 1;
}
#endif
#ifdef START
int resize(struct holder *h, struct pool *p, size_t n);
#pragma GCC visibility push(hidden)
static unsigned char used[4]; static _Alignas(16) unsigned char block[4][64];
OWN void *my_alloc(struct pool *p, size_t n) { if (n > 64) return 0; for (int i = 0; i < 4; i++) if (!used[i]) { used[i] = 1; return block[i]; } return 0; }
OWN void my_release(struct pool *p, void *b) { for (int i = 0; i < 4; i++) if (b == block[i]) used[i] = 0; }
OWN void *my_renew(struct pool *p, void *old, size_t n) { unsigned char *b = my_alloc(p, n); if (!b) return 0; for (size_t i = 0; i < n; i++) b[i] = ((unsigned char *)old)[i]; my_release(p, old); return b; }
void _start(void) {
  struct pool p; p.alloc = my_alloc; p.renew = my_renew; p.release = my_release; __asm__ volatile("" ::: "memory");
  struct holder h = {0, 0};
  int bad = !resize(&h, &p, 8) || h.text != block[0];
  h.text[0] = 7; h.text[1] = 9;
  bad = bad || !resize(&h, &p, 40) || h.text != block[1] || h.text[0] != 7 || h.text[1] != 9 || used[0] || !used[1] || resize(&h, &p, 100) || h.size != 40 || !used[1] || !resize(&h, &p, 0) || h.text || h.size || used[1];
  register long x8 __asm__("x8") = 93; register long x0 __asm__("x0") = bad; __asm__ volatile("svc 0" :: "r"(x8), "r"(x0)); for (;;) ; }
#endif
