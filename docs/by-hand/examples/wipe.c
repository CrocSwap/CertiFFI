/* Built with gcc -O2 -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 wipe.c -o wipe.elf (Ubuntu 24.04, gcc 13.3.0, glibc 2.39-0ubuntu8.9). */
/* Our own example: a session is over, its key is erased, and its state says so. gcc turns explicit_bzero into a call of __explicit_bzero_chk. */
#include <string.h>
struct session { unsigned char key[32]; long open; };
__attribute__((noinline)) void session_end(struct session *s) { explicit_bzero(s->key, sizeof s->key); s->open = 0; }
int main(int argc, char **argv) { static struct session s; s.open = argc; s.key[argc % 32] = 7; session_end(&s); return s.open != 0 || s.key[argc % 32] != 0; }
