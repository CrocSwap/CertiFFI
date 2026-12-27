// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 clear.c -o clear.elf
#include <stdint.h>
struct eight { uint64_t a[8]; };
__attribute__((noinline)) void clear8(struct eight *p) { *p = (struct eight){0}; }
int main(void) {
    struct eight x = {{1, 2, 3, 4, 5, 6, 7, 8}};
    clear8(&x);
    for (int i = 0; i < 8; i++) if (x.a[i]) return 1;
    return 0;
}
