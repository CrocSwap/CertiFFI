/* own examples, not a real program: each function needs something of BOTH sides of the join (own stack, outStruct, outArray, local struct or array; and a C int as a length, a struct that may be NULL, a jump at the end).
   gcc -O2 -fno-tree-vectorize -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o mix.elf mix.c */
#include <stdint.h>
struct meter { uint64_t used, limit; };
struct vec { const uint64_t *data; uint64_t len; };
struct slice { const uint64_t *data; int len; };
/* the called functions */
__attribute__((noipa)) void start(struct meter *m, uint64_t limit) { m->used = 0; m->limit = limit; }
__attribute__((noipa)) void split(uint64_t *a, uint64_t x) { a[0] = x >> 32; a[1] = x & 0xffffffff; }
__attribute__((noipa)) uint64_t head(const uint64_t *d, int n) { return n > 0 ? d[0] : 0; }
__attribute__((noipa)) void feed(struct meter *m, const uint64_t *d, int n) { if (n > 0) m->used += d[0]; }
__attribute__((noipa)) uint64_t get_first(const struct vec *v) { if (!v || !v->len) return 0; return v->data[0]; }
/* without a call */
__attribute__((noipa)) void copied(struct meter *o, const struct vec *v) { o->used = v && v->len ? v->data[0] : 0; o->limit = 1; }      /* outStruct; or null */
__attribute__((noipa)) void noted(uint64_t *a, const uint64_t *d, int n) { a[0] = n > 0 ? d[0] : 0; a[1] = 7; }                         /* outArray; C int */
/* with calls */
__attribute__((noipa)) uint64_t session(const uint64_t *d, int n, uint64_t limit) { struct meter l; start(&l, limit); feed(&l, d, n); return l.used; }   /* local struct; C int */
__attribute__((noipa)) uint64_t slice_session(const struct slice *s, uint64_t limit) { struct meter l; start(&l, limit); feed(&l, s->data, s->len); return l.used; }   /* local struct; C int in a struct */
__attribute__((noipa)) uint64_t half_first(const struct vec *v, uint64_t x) { uint64_t d[2]; split(d, x); return d[0] + get_first(v); } /* local array; or null */
__attribute__((noipa)) void handed(uint64_t *a, const uint64_t *d, int n) { uint64_t t = head(d, n); split(a, t); a[0] = t; }          /* outArray handed on; C int */
__attribute__((noipa)) uint64_t kept(struct meter *m, const uint64_t *d, int n, uint32_t x) { volatile uint32_t k = x; start(m, 3); m->used = k; return head(d, n); }   /* 32-bit value on the own stack; C int; jump at the end */
void _start(void) { for (;;) ; }
