/* Built with gcc -O2 -fno-stack-protector -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none read_code4.c -o read_code4.elf (Ubuntu 24.04, gcc 13.3.0, glibc 2.39-0ubuntu8.9). */
/* THE WRONG PROGRAM beside read_code.c: up to 8 bytes are to be copied, but the C library is told that the target has only 4. For more than 4 it ends the program. See joint-claim.md. */
#include <stddef.h>
void *__memcpy_chk(void *, const void *, size_t, size_t);
__attribute__((noinline)) unsigned long read_code(const unsigned char *from, size_t n) { unsigned long code = 0; __memcpy_chk(&code, from, n, 4); return code; }
int main(int argc, char **argv) { return read_code((const unsigned char *)argv[0], argc < 8 ? (size_t)argc : 8) == 0; }
