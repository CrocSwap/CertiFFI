/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
#include <string.h>
/* Our own example for the joint claim: the bytes that a text needs, its zero included; 0 for NULL. */
__attribute__((noinline)) unsigned long text_size(const char *s) { return s ? strlen(s) + 1 : 0; }
int main(int argc, char **argv) { return (int)text_size(argc > 1 ? argv[1] : 0); }
