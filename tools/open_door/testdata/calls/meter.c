/* Two functions that keep values on their own stack beside a call.
   gcc 13.3.0: gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 meter.c -o meter.elf */
#include <stdint.h>
struct meter { uint32_t used; uint32_t limit; uint32_t rounds; };
__attribute__((noipa)) void restart(struct meter *m) { m->used = 0; m->rounds = 0; }
/* the restart is the rare way: gcc keeps `n` on the stack beside the call */
uint64_t charge(struct meter *m, uint64_t n) { if (__builtin_expect(m->used >= m->limit, 0)) restart(m); m->used += 1; return n + m->used; }
/* n restarts, the limits added up: two registers are saved only on the way into the loop */
uint64_t limits(struct meter *m, uint64_t n, uint64_t start) { uint64_t t = start; for (uint64_t i = 0; i < n; i++) { restart(m); t += m->limit; } return t; }
int main(void) { struct meter m = {5, 5, 1}; return (int)(charge(&m, 1) + limits(&m, 2, 0)) - 12; }
