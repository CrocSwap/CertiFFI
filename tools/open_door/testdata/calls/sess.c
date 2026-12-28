/* own examples: a called function gets a local struct together with an array, or a local array (gcc -O2 -fno-stack-protector) */
#include <stdint.h>
struct meter { uint64_t used, limit; };
/* writes every field, reads none */
__attribute__((noipa)) void start(struct meter *m, uint64_t limit) { m->used = 0; m->limit = limit; }
/* a struct and an array that is only read */
__attribute__((noipa)) void feed(struct meter *m, const uint64_t *d, uint64_t n) { if (n) m->used += d[0]; }
/* a struct that is only read, and an array that is written */
__attribute__((noipa)) void tell(const struct meter *m, uint64_t *a) { a[0] = m->used + 1; a[1] = m->limit; }
/* the usual form: init(&c); update(&c, data, n); */
__attribute__((noipa)) uint64_t session(const uint64_t *d, uint64_t n, uint64_t limit) { struct meter l; start(&l, limit); feed(&l, d, n); return l.used; }
__attribute__((noipa)) uint64_t report(uint64_t *a, uint64_t limit) { struct meter l; start(&l, limit); tell(&l, a); return l.limit; }
/* a local array */
__attribute__((noipa)) uint64_t pair_sum(const uint64_t *d) { return d[0] + d[1]; }
__attribute__((noipa)) void fold(uint64_t *a) { a[0] += a[1]; }
__attribute__((noipa)) void total(struct meter *m, uint64_t a, uint64_t b) { uint64_t d[2] = {a, b}; m->used = pair_sum(d); }
__attribute__((noipa)) uint64_t folded(struct meter *m, uint64_t a, uint64_t b) { uint64_t d[2] = {a, b}; fold(d); m->used = d[0]; return d[1]; }
int main(void) { uint64_t d[2] = {5, 6}, a[2]; struct meter m = {1, 2}; if (session(d, 2, 9) != 5 || session(d, 0, 9) != 0) return 1; if (report(a, 8) != 8 || a[0] != 1 || a[1] != 8) return 2;
  total(&m, 3, 4); if (m.used != 7 || m.limit != 2) return 3; if (folded(&m, 10, 20) != 20 || m.used != 30) return 4; return 0; }
