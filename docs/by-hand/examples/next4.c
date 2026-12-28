// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 next4.c -o next4.elf
struct quad { unsigned a, b, c, d; };
__attribute__((noinline)) void next4(struct quad *p) { p->a += 1; p->b += 1; p->c += 1; p->d += 1; }
int main(void) {
    struct quad x = {1, 2, 0xffffffff, 4};
    next4(&x);
    return !(x.a == 2 && x.b == 3 && x.c == 0 && x.d == 5);
}
