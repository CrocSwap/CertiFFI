/* The library of the example `pick_next`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -mgeneral-regs-only -mbranch-protection=standard -fPIC -shared -Wl,-z,now pick_next.c -o pick_next.so
   gcc on Ubuntu signs return addresses (paciasp, autiasp) also without -mbranch-protection=standard. It stands here so that every gcc does it. */
static const unsigned table[4] = { 3, 5, 7, 11 };
static unsigned last;
__attribute__((noinline, noclone)) static unsigned twice(unsigned x) { return x + x; }
unsigned pick_next(unsigned i) { unsigned v = table[i & 3]; last += v; return twice(v) + 1; }
unsigned seen(void) { return last; }
