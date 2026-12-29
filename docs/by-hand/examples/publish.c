// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 publish.c -o publish.elf
#include <stdint.h>
struct slot { uint64_t data; uint32_t ready; };
/* The store of `ready` has release order: another thread that reads 1 there with an acquire load also reads the new `data`. gcc makes STLR of it. */
__attribute__((noinline)) void publish(struct slot *p, uint64_t v) {
    p->data = v;
    __atomic_store_n(&p->ready, 1, __ATOMIC_RELEASE);
}
int main(void) {
    struct slot s = {1, 0};
    publish(&s, 7);
    return !(s.data == 7 && s.ready == 1);
}
