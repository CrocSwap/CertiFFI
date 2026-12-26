/* Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fno-stack-protector -static -no-pie one.c -o one.elf */
/* An example of a function with its own stack that saves ONE register and keeps ONE number in memory.
   gcc 13.3 -O2 -fno-stack-protector -static -no-pie. The empty asm lines do nothing when the code runs. */
#include <stdint.h>
uint64_t one(uint64_t a, uint64_t b) {
  uint64_t t = a;
  register uint64_t x asm("x19") = a + b;
  asm volatile("" : "+r"(x), "+m"(t));
  return x - t;
}
int main(void) { return (int)one(3, 5); }
