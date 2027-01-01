/* The program of the example `power`: x to the power n, by squaring. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 power.c -o power.elf */
#include <stdint.h>
__attribute__((noinline)) uint64_t power(uint64_t x, uint64_t n) { uint64_t r = 1; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return r; }
int main(int c, char **v) { return (int)power((uint64_t)c, (uint64_t)(uintptr_t)v & 7); }
