/* The program of the example `choose`. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -static -no-pie -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 choose.c -o choose.elf
   note(x) puts x into the variable `last` and answers the lowest bit of x, over a place on its stack. The claim about it says less: it answers 0 or 1. So the proof of `choose` has to be right for both. */
#include <stdio.h>
#include <stdlib.h>
unsigned long last;
__attribute__((noinline, noclone)) unsigned long note(unsigned long x) { volatile unsigned long t = x; last = x; return t & 1; }
__attribute__((noinline, noclone)) unsigned long choose(unsigned long x) { return note(x) ? 10 : 20; }
int main(int c, char **v) { printf("%lu %lu\n", choose(c > 1 ? strtoul(v[1], 0, 0) : 7), last); return 0; }
