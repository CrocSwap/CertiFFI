/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim: ONE function, `tenfold`, assumed TWICE, each time with its own description and its own place.
   At the first call the description says: only for 1, and the answer is 10. At the second: only for 2, and the answer is 20. two_ways() = 20.
   As in a program that calls fprintf with two formats.
   shared_way is the WRONG program for this: both calls go through ONE `bl`, in a loop, so one place would have to carry both descriptions. */
#include <stdio.h>
unsigned int two_ways(void);
unsigned int shared_way(void);
__attribute__((noinline)) unsigned int tenfold(unsigned int k) { __asm__(""); return 10 * k; }
__asm__(".text\n.p2align 2\n.global two_ways\n.type two_ways,%function\ntwo_ways:\n"
  "  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  mov w0, #1\n  bl tenfold\n  mov w0, #2\n  bl tenfold\n  ldp x29, x30, [sp], #16\n  ret\n.size two_ways, .-two_ways\n"
  ".global shared_way\n.type shared_way,%function\nshared_way:\n"
  "  stp x29, x30, [sp, #-32]!\n  mov x29, sp\n  str x19, [sp, #16]\n  mov w19, #1\n1:  mov w0, w19\n  bl tenfold\n  add w19, w19, #1\n  cmp w19, #3\n  b.ne 1b\n"
  "  ldr x19, [sp, #16]\n  ldp x29, x30, [sp], #32\n  ret\n.size shared_way, .-shared_way\n");
int main(void) { printf("%u %u\n", two_ways(), shared_way()); return 0; }
