/* own examples: 32-bit values kept on the function's own stack beside a call.
   gcc 13.3.0: gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 small.c -o small.elf */
#include <stdint.h>
struct meter { uint32_t used; uint32_t limit; uint32_t rounds; };
__attribute__((noipa)) void restart(struct meter *m) { m->used = 0; m->rounds = 0; }
/* the restart is the rare way: one number of 32 bits stands on the stack beside the call */
uint32_t charge32(struct meter *m, uint32_t n) { if (__builtin_expect(m->used >= m->limit, 0)) restart(m); m->used += 1; return n + m->used; }
/* two numbers of 32 bits */
uint32_t charge_two(struct meter *m, uint32_t n, uint32_t more) { if (__builtin_expect(m->used >= m->limit, 0)) restart(m); m->used += more; return n + m->used; }
/* 64 and 32 bits side by side */
uint64_t charge_mix(struct meter *m, uint64_t n, uint32_t more) { if (__builtin_expect(m->used >= m->limit, 0)) restart(m); m->used += more; return n + m->used; }
int main(void) { struct meter m = {5, 5, 1}; uint32_t a = charge32(&m, 1); uint32_t b = charge_two(&m, 1, 2); uint64_t c = charge_mix(&m, 1, 1); return !(a == 2 && b == 4 && c == 5 && m.used == 4); }
