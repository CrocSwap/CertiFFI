/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* WRONG program for `call_own`: the known function overwrites x30 before its `ret`, so it does not come back behind the `blr`. */
#include <stdio.h>
unsigned long lost(unsigned long x);
__asm__(".text\n.p2align 2\n.global lost\n.type lost,%function\nlost:\n  add x0, x0, x0\n  mov x30, x0\n  ret\n.size lost, .-lost\n");
int main(void) { printf("%p\n", (void *)lost); return 0; }
