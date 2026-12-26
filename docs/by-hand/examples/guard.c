/* Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -fstack-protector-strong -static -no-pie -Wl,-Ttext-segment=0x10000000 guard.c -o guard.elf */
#include <stdint.h>
/* Writes the 8 bytes of x into an array on the stack and adds them up. */
__attribute__((noinline)) uint64_t bytesum(uint64_t x) {
  uint8_t t[8];
  for (int i = 0; i < 8; i++) { t[i] = (uint8_t)x; x >>= 8; }
  uint64_t s = 0;
  for (int i = 0; i < 8; i++) s += t[i];
  return s;
}
int main(int c, char **v) { return (int)bytesum((uint64_t)c); }
