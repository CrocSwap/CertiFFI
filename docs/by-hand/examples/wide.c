// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 wide.c -o wide.elf
#include <stdint.h>
struct four { uint64_t a, b, c, d; };
struct two { uint64_t a, b; };
struct ints { uint32_t a, b; };
__attribute__((noinline)) void copy4(struct four *to, const struct four *from) { *to = *from; }
__attribute__((noinline)) void copy2(struct two *to, const struct two *from) { uint64_t a = from->a, b = from->b; to->a = a; to->b = b; }
__attribute__((noinline)) void copyi(struct ints *to, const struct ints *from) { uint32_t a = from->a, b = from->b; to->a = a; to->b = b; }
__attribute__((noinline)) int copy4_ok(struct four *to, const struct four *from) { copy4(to, from); return 0; }
int main(void) {
    struct four x = {1, 2, 3, 4}, y; struct two p = {5, 6}, q; struct ints i = {7, 8}, j;
    copy4(&y, &x); copy2(&q, &p); copyi(&j, &i);
    return !(y.a == 1 && y.d == 4 && q.b == 6 && j.a == 7 && j.b == 8);
}
