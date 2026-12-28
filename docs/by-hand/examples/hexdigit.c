/* The shared library of the example `hexdigit`. Linux may load it at any address. Ubuntu 24.04:
   gcc -O2 -shared -fPIC -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none hexdigit.c -o hexdigit.so */
#include <stdint.h>
static const uint8_t hextab[16] = "0123456789abcdef";
__attribute__((noinline, noclone)) unsigned hexdigit(unsigned x) { return hextab[x & 15u]; }
