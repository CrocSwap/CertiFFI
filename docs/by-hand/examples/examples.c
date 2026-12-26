/* Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 examples.c -o examples.elf */
#include <stdint.h>
struct item { uint32_t count; uint64_t price; };
struct pair { uint64_t a; uint64_t b; };
uint64_t total(const struct item *p) { return p->price * p->count; }
void set_b(struct pair *p, uint64_t v) { p->b = v; }
uint64_t sum_ab(const struct pair *p) { return p->a + p->b; }

struct job { uint64_t seed; uint64_t count; };
uint64_t draw(const struct job *p) {
  uint64_t x = p->seed;
  for (uint64_t n = p->count; n != 0; n--) x = x * 5 + 1;
  return x;
}
int main(void) { return 0; }
