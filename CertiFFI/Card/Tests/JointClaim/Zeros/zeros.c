/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for buffers behind an array of structs: how many zero bytes stand in the buffers of the pieces with kind 0?
   A piece of another kind has no buffer that may be looked at: its pointer may be anything. */
struct piece { const unsigned char *data; unsigned len, kind; };
__attribute__((noinline)) unsigned long zeros(const struct piece *p, unsigned long n) {
  unsigned long found = 0;
  for (unsigned long i = 0; i < n; i++) {
    if (p[i].kind != 0) continue;
    for (unsigned j = 0; j < p[i].len; j++)
      if (p[i].data[j] == 0) found++;
  }
  return found;
}
static const unsigned char some[4] = {7, 0, 9, 0};
static const struct piece pieces[] = {{some, 4, 0}, {some, 3, 0}, {(const unsigned char *)8, 5, 1}, {0, 0, 0}};
int main(int c, char **v) { (void)v; return zeros(pieces, 3 + (unsigned long)c) == 3 ? 0 : 1; }
