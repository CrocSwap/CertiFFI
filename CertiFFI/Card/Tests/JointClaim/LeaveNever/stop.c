/* Ubuntu 24.04, gcc 13.3.0:
   F="-O2 -static -no-pie -nostdlib -ffreestanding -fno-stack-protector -mbranch-protection=none -fno-asynchronous-unwind-tables"
   gcc $F -Wl,-Ttext-segment=0x10000000 -o stop.elf stop.c
   Our own example: a function that never comes back. An odd number goes to `die`, an even one to `leave`, both by a call.
   The last instruction of `stop` is such a call: nothing of `stop` stands behind it. */
__attribute__((noreturn, noinline, noclone)) void leave(unsigned long code) { for (;;) __asm__ volatile("" :: "r"(code)); }
__attribute__((noreturn, noinline, noclone)) void die(unsigned long code) { for (;;) __asm__ volatile("nop" :: "r"(code)); }
__attribute__((noreturn, noinline, noclone)) void stop(unsigned long n) { if (n & 1) die(n + 100); leave(n >> 1); }
__attribute__((noinline, noclone)) unsigned long back(unsigned long n) { if (n & 1) die(n + 100); return n >> 1; }
__attribute__((noinline, noclone)) void spin(unsigned long n) { if (n & 1) die(n + 100); for (;;) __asm__ volatile("nop"); }
void _start(void) { stop(back(6)); }
