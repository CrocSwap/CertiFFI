/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim, version 8: a jump through a register that lands in our own code, then a call of a function that Lean does not know (`length`, it goes on to strlen), then the return.
   jump_size(s) = s ? strlen(s) + 1 : 0. far_size is the WRONG program: the same jump lands 4 bytes further, behind the instruction that saves x30. */
#include <string.h>
#include <stdio.h>
__attribute__((noinline)) unsigned long length(const char *s) { return strlen(s); }
unsigned long jump_size(const char *s);
unsigned long far_size(const char *s);
#define BODY(name, place) \
  ".global " name "\n.type " name ",%function\n" name ":\n" \
  "  cbz x0, 2f\n  adr x16, " place "\n  br x16\n2: mov x0, #0\n  ret\n" \
  "1: stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  bl length\n  add x0, x0, #1\n  ldp x29, x30, [sp], #16\n  ret\n.size " name ", .-" name "\n"
__asm__(".text\n.p2align 2\n" BODY("jump_size", "1f") BODY("far_size", "1f + 4"));
int main(int argc, char **argv) { printf("%lu\n", jump_size(argc > 1 ? argv[1] : 0)); return 0; }
