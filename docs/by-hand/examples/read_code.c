/* Built with gcc -O2 -fno-stack-protector -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 read_code.c -o read_code.elf (Ubuntu 24.04, gcc 13.3.0, glibc 2.39-0ubuntu8.9). */
/* Our own example: a code of up to 8 bytes is read out of a message, the first byte is the lowest. gcc knows that the target has 8 bytes, but not that n fits, and turns memcpy into a call of __memcpy_chk. */
#include <string.h>
__attribute__((noinline)) unsigned long read_code(const unsigned char *from, size_t n) { unsigned long code = 0; memcpy(&code, from, n); return code; }
int main(int argc, char **argv) { return read_code((const unsigned char *)argv[0], argc < 8 ? (size_t)argc : 8) == 0; }
