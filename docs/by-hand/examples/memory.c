/* Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 memory.c -o memory.elf */
#include <stdint.h>
#include <string.h>
struct in { uint64_t a; uint64_t b; };
struct out { struct in *p; };
struct gap { uint64_t a; uint64_t b; uint64_t c; };
uint64_t followed(const struct out *o) { return o->p->a + o->p->b; }
uint32_t read32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
void mark(struct gap *p, uint64_t v, uint64_t w) { p->a = v; p->c = w; }
int main(void) { return 0; }
