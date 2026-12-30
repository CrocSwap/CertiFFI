/* Built with gcc -O2 -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none wipe16.c -o wipe16.elf (Ubuntu 24.04, gcc 13.3.0, glibc 2.39-0ubuntu8.9). */
/* THE WRONG PROGRAM beside wipe.c: 32 bytes are to be erased, but the C library is told that the target has only 16. It then ends the program. See joint-claim.md. */
#include <stddef.h>
struct session { unsigned char key[32]; long open; };
void __explicit_bzero_chk(void *, size_t, size_t);
__attribute__((noinline)) void session_end(struct session *s) { __explicit_bzero_chk(s->key, sizeof s->key, 16); s->open = 0; }
int main(int argc, char **argv) { static struct session s; s.open = argc; s.key[argc % 32] = 7; session_end(&s); return s.open != 0 || s.key[argc % 32] != 0; }
