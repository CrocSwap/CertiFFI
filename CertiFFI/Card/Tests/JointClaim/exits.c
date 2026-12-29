/* Two functions of our own that may leave for good. Ubuntu 24.04, gcc 13.3.0:
   F="-O2 -ffreestanding -fno-builtin -fno-tree-vectorize -fno-stack-protector -fno-pic -mbranch-protection=none"
   gcc $F -static -nostdlib -no-pie -Wl,--build-id=none,-Ttext-segment=0x10000000 -o exits.elf exits.c
   `stop` never comes back; the compiler knows it and calls it by `bl`. `halt` never comes back either, but `noipa` keeps the compiler from seeing it, so it jumps there with a plain `b`. */
__attribute__((noinline, noreturn)) void stop(unsigned long why) { for (;;) __asm__ volatile("" :: "r"(why)); }
__attribute__((noipa)) unsigned long halt(unsigned long why) { for (;;) __asm__ volatile("" :: "r"(why)); }
/* n / 2 for an even n; for an odd n it goes to stop(n + 100). */
__attribute__((noinline)) unsigned long half(unsigned long n) { if (n & 1) stop(n + 100); return n / 2; }
/* n + 1 for n below 10; else it goes to halt(n). */
__attribute__((noinline)) unsigned long next(unsigned long n) { if (n >= 10) return halt(n); return n + 1; }
void _start(void) { next(half(4)); for (;;); }
