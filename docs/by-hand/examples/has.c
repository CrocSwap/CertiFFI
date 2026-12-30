/* The example `has`: a list linked by pointers that is only read. Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 has.c -o has.elf */
struct item { struct item *next; long number; };
__attribute__((noinline)) int has(const struct item *p, long number)
{
    for (; p; p = p->next)
        if (p->number == number) return 1;
    return 0;
}
int main(void)
{
    struct item c = {0, 11}, b = {&c, 9}, a = {&b, 7};
    return !(has(&a, 9) == 1 && has(&a, 8) == 0 && has(0, 7) == 0);
}
