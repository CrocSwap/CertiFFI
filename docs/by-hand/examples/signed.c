/* Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -mbranch-protection=standard -fno-omit-frame-pointer -mno-omit-leaf-frame-pointer -static -no-pie \
     -Wl,-Ttext-segment=0x10000000 signed.c -o signed.elf
   The function signs its return address (paciasp) and checks it before it returns (autiasp). */
#include <stdint.h>
/* Room for n bytes: one eighth more, and 13 for a header. */
uint64_t room(uint64_t n) { return n + (n >> 3) + 13; }
int main(void) { return 0; }
