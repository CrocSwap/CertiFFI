/* Built with gcc -O2 -static -no-pie -fno-optimize-sibling-calls -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 more.c -o more.elf (Ubuntu 24.04, gcc 13.3.0, glibc 2.39-0ubuntu8.9). */
/* Our own example: a block with two numbers gets room for eight. The answer is NULL, and the old block is still there; or the new block, which begins with the two numbers, and the old one is gone. */
#include <stdlib.h>
__attribute__((noinline)) long *more(long *p) { return realloc(p, 8 * sizeof *p); }
int main(void) {
  long *p = malloc(2 * sizeof *p), *q;
  if (!p) return 1;
  p[0] = 7; p[1] = 9;
  q = more(p);
  if (!q) { free(p); return 2; }
  int bad = q[0] != 7 || q[1] != 9;
  free(q);
  return bad;
}
