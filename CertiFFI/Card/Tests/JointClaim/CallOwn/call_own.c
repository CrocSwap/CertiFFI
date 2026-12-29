/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim, version 8: a call through a register (`blr`) of a function that Lean knows. It lands in our own code, comes back by its `ret`, and the caller goes on.
   call_own(x) = 2 * x + 1. The helper `twice` stands in `reaches`. far_call is the WRONG program: the same call goes to the second instruction of the helper. */
#include <stdio.h>
#include <stdlib.h>
unsigned long call_own(unsigned long x);
unsigned long far_call(unsigned long x);
unsigned long twice(unsigned long x);
#define BODY(name, place) \
  ".global " name "\n.type " name ",%function\n" name ":\n" \
  "  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  adr x16, " place "\n  blr x16\n  add x0, x0, #1\n  ldp x29, x30, [sp], #16\n  ret\n.size " name ", .-" name "\n"
__asm__(".text\n.p2align 2\n" BODY("call_own", "twice") BODY("far_call", "twice + 4")
  ".global twice\n.type twice,%function\ntwice:\n  add x0, x0, x0\n  ret\n.size twice, .-twice\n");
int main(int argc, char **argv) { printf("%lu\n", call_own(argc > 1 ? strtoul(argv[1], 0, 0) : 20)); return 0; }
