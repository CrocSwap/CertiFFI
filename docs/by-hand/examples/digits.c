/* The program of the example `digits`. Ubuntu 24.04, gcc 13.3.0:
   gcc -O2 -static -no-pie -fno-stack-protector digits.c -o digits.elf */
#include <stdint.h>
#include <stddef.h>
/* The lowest 20 octal digits of x, the highest of them first; from 2^60 on the higher ones are missing. t is written at n++, read back at --n. Below 2^57 the rest of t is never written. */
size_t digits(uint8_t *out, uint64_t x) {
    uint8_t t[20];
    size_t n = 0, k = 0;
    do { t[n++] = (uint8_t)('0' + (x & 7)); x >>= 3; } while (x != 0 && n < 20);
    while (n > 0) out[k++] = t[--n];
    return k;
}
int main(void) { uint8_t out[20]; return (int)digits(out, 83); }
