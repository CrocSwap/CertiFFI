/* priced: the compiler has seen the code of the function that it calls, and keeps a value in x2 across the call.
   gcc -O2 -static -no-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 priced.c -o priced.elf
   The calling convention lets `rate` change x2. gcc knows that this `rate` does not, and saves nothing (-fipa-ra, part of -O2). */
__attribute__((noinline)) static unsigned rate(unsigned kind)
{
    switch (kind) {
    case 0: return 3;
    case 1: return 17;
    case 2: return 5;
    case 3: return 40;
    case 4: return 11;
    case 5: return 29;
    default: return 0;
    }
}

__attribute__((noipa)) unsigned priced(unsigned kind, unsigned count) { return rate(kind) + count; }

/* The program: ends with 0 if priced(1, 7) is 17 + 7. */
void _start(void)
{
    register long x0 __asm__("x0") = priced(1, 7) != 24;
    register long x8 __asm__("x8") = 93;             /* exit */
    __asm__ volatile("svc 0" : : "r"(x0), "r"(x8));
    __builtin_unreachable();
}
