/* Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 count.c -o count.elf
   noipa: without it gcc knows which registers zero_count leaves alone, and reset_count keeps c in x0 over the call. */
#include <stdint.h>
struct count { uint32_t n, last, id; };
__attribute__((noipa)) void zero_count(struct count *c) { c->last = c->n; c->n = 0; }
__attribute__((noipa)) uint32_t reset_count(struct count *c) { zero_count(c); return c->last; }
int main(void) { struct count c = {5, 0, 7}; return !(reset_count(&c) == 5 && c.n == 0 && c.id == 7); }
