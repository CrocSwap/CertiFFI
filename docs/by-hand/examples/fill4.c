// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 fill4.c -o fill4.elf
#include <stddef.h>
#include <stdint.h>
typedef uint32_t four __attribute__((vector_size(16), aligned(4), may_alias));
__attribute__((noinline)) void fill4(uint32_t *p, size_t n) {
    four *v = (four *)p;
    for (size_t i = 0; i < n; ++i) v[i] = (four){1, 1, 1, 1};
}
int main(void) {
    uint32_t x[9] = {0};
    fill4(x, 2);
    return !(x[0] == 1 && x[7] == 1 && x[8] == 0);
}
