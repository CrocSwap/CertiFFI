/* The program of the example `down`: a function that calls itself. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none down.c -o down.elf
   down(n) = n + (n - 1) + ... + 1. Each level above 0 takes 16 bytes of stack. It is written in assembly because gcc -O2 makes a loop of the C text
   `return n ? n + down(n - 1) : 0;`. */
#include <stdio.h>
#include <stdlib.h>
unsigned long down(unsigned long n);
__asm__(".text\n.p2align 2\n.global down\n.type down,%function\ndown:\n"
  "  cbz x0, 1f\n  stp x19, x30, [sp, #-16]!\n  mov x19, x0\n  sub x0, x0, #1\n  bl down\n  add x0, x0, x19\n  ldp x19, x30, [sp], #16\n1: ret\n.size down, .-down\n");
int main(int c, char **v) { printf("%lu\n", down(c > 1 ? strtoul(v[1], 0, 0) : 100)); return 0; }
