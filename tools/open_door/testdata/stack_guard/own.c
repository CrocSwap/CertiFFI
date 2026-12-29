#include <stdint.h>
/* Writes the 8 bytes of x into b, the lowest first. */
__attribute__((noinline)) void fill(uint8_t *b, uint64_t x) { for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i)); }
/* The sum of the 8 bytes of x. The buffer is local, so gcc on Ubuntu adds a guard without being asked. */
uint32_t digit_sum(uint64_t x) { uint8_t b[8]; fill(b, x); uint32_t s = 0; for (int i = 0; i < 8; i++) s += b[i]; return s; }
int main(int c, char **v) { (void)v; return (int)digit_sum((uint64_t)c * 0x0102030405060708u); }
