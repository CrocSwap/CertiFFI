/* own examples: a called function fills an array (gcc -O2 -fno-stack-protector) */
#include <stdint.h>
struct meter { uint64_t used, limit; };
/* every element is written once, none is read */
__attribute__((noipa)) void split(uint64_t *a, uint64_t x) { a[0] = x >> 32; a[1] = x & 0xffffffff; }
__attribute__((noipa)) void digest(const struct meter *m, uint32_t *o) { o[0] = m->used; o[1] = m->limit; o[2] = m->used + m->limit; o[3] = m->used ^ m->limit; }
__attribute__((noipa)) void mark(uint8_t *t, uint32_t a, uint32_t b) { t[0] = a; t[1] = b; }
/* the local array has no value before the call */
__attribute__((noipa)) uint64_t halves(struct meter *m, uint64_t x) { uint64_t d[2]; split(d, x); m->used = d[0]; return d[1]; }
__attribute__((noipa)) uint64_t marked(struct meter *m, uint32_t a, uint32_t b) { uint8_t t[2]; mark(t, a, b); m->used = t[1]; return t[0]; }
/* an array of the caller goes on to a function that only writes it */
__attribute__((noipa)) uint64_t handed(uint64_t *a, uint64_t x) { split(a, x); return x + 1; }
/* the usual form: init(&c); update(&c, data, n); final(&c, out); */
__attribute__((noipa)) void start(struct meter *m, uint64_t limit) { m->used = 0; m->limit = limit; }
__attribute__((noipa)) void feed(struct meter *m, const uint64_t *d, uint64_t n) { if (n) m->used += d[0]; }
__attribute__((noipa)) uint32_t digested(const uint64_t *d, uint64_t n, uint64_t limit) { struct meter l; uint32_t o[4]; start(&l, limit); feed(&l, d, n); digest(&l, o); return o[0] ^ o[1]; }
/* a loop writes the elements in order */
__attribute__((noipa)) void spread(uint64_t *a, uint64_t n, uint64_t x) { for (uint64_t i = 0; i < n; i++) a[i] = x; }
__attribute__((noipa, optimize("no-tree-vectorize", "no-tree-loop-distribute-patterns"))) void level(uint64_t *a, uint64_t x) { for (uint64_t i = 0; i < 8; i++) a[i] = x; }
__attribute__((noipa)) uint64_t leveled(struct meter *m, uint64_t x) { uint64_t w[8]; level(w, x); m->used = w[0]; return w[7]; }
/* a constant table beside a struct that is only written */
static const uint16_t price[4] = {3, 5, 8, 13};
__attribute__((noipa)) void priced(struct meter *m, uint32_t kind, uint64_t limit) { m->used = kind < 4 ? price[kind] : 0; m->limit = limit; }
int main(void) { uint64_t d[2] = {5, 6}, a[2]; struct meter m = {1, 2}; if (halves(&m, 0x300000004) != 4 || m.used != 3) return 1; if (marked(&m, 259, 7) != 3 || m.used != 7) return 2;
  if (handed(a, 0x500000009) != 0x50000000a || a[0] != 5 || a[1] != 9) return 3; if (digested(d, 2, 9) != 12) return 4; spread(a, 2, 4); if (a[0] != 4 || a[1] != 4) return 5;
  if (leveled(&m, 10) != 10 || m.used != 10) return 6; priced(&m, 2, 1); if (m.used != 8 || m.limit != 1) return 7; priced(&m, 4, 1); return m.used != 0; }
