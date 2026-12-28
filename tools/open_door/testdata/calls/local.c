/* own examples: the address of a local goes to a called function (gcc -O2 -fno-stack-protector) */
#include <stdint.h>
struct meter { uint64_t used, limit; };
__attribute__((noipa)) void restart(struct meter *m) { m->used = 0; }
/* the local is all written before the call; the callee changes one field, the other must be what it was */
__attribute__((noipa)) uint64_t scratch(struct meter *m, uint64_t v) {
  struct meter l = {v, m->limit}; restart(&l); return l.used + l.limit; }
/* two calls: one with the caller's struct, one with the local; afterwards both are read */
__attribute__((noipa)) uint64_t both(struct meter *m, uint64_t v) {
  struct meter l = {v, m->used}; restart(m); restart(&l); return m->limit + l.limit + l.used; }
/* the local is not written before the call: only the field that the callee writes may be read */
__attribute__((noipa)) uint64_t fresh(struct meter *m, uint64_t v) {
  struct meter l; __asm__("" : "=m"(l)); restart(&l); m->used = v; return l.used + m->limit; }
int main(void) { struct meter m = {5, 7};
  if (scratch(&m, 3) != 7 || m.used != 5 || m.limit != 7) return 1;
  if (both(&m, 3) != 12 || m.used != 0) return 2;
  if (fresh(&m, 9) != 7 || m.used != 9) return 3; return 0; }
