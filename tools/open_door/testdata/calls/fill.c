/* own examples: a called function fills a local (gcc -O2 -fno-stack-protector) */
#include <stdint.h>
struct meter { uint64_t used, limit; };
struct reading { uint32_t value; uint16_t unit; uint8_t valid, channel; };
/* writes every field, reads none */
__attribute__((noipa)) void start(struct meter *m, uint64_t limit) { m->used = 0; m->limit = limit; }
__attribute__((noipa)) void sample(struct reading *r, uint32_t v, uint32_t u, uint32_t ok) { r->value = v; r->unit = u; r->valid = ok; r->channel = 0; }
/* the local has no value before the call */
__attribute__((noipa)) uint64_t opened(struct meter *m, uint64_t v) { struct meter l; start(&l, v); m->used = l.used; return l.limit + m->limit; }
/* the local is filled, and a second function reads and changes it */
__attribute__((noipa)) void add(struct meter *m, uint64_t n) { m->used += n; }
__attribute__((noipa)) uint64_t twostep(struct meter *m, uint64_t v) { struct meter l; start(&l, v); add(&l, 5); m->limit = l.limit; return l.used; }
/* fields of 16 and 8 bits */
__attribute__((noipa)) uint64_t probe(struct meter *m, uint32_t v, uint32_t u, uint32_t ok) { struct reading r; sample(&r, v, u, ok); if (r.valid) m->used = r.value; return r.unit; }
int main(void) { struct meter m = {1, 2}; if (opened(&m, 9) != 11 || m.used != 0) return 1; if (twostep(&m, 8) != 5 || m.limit != 8) return 2;
  if (probe(&m, 77, 65539, 1) != 3 || m.used != 77 || probe(&m, 5, 4, 256) != 4 || m.used != 77) return 3; return 0; }
