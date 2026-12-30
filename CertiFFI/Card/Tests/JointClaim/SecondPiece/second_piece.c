/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for buffers behind structs in a function that also WRITES: the first byte of the second piece, or 0 if that piece is empty.
   The 0 is stored BEFORE the struct and its buffer are read: if `out` lay in one of them, the answer would be another one. */
struct piece { const unsigned char *data; unsigned long len; };
__attribute__((noinline)) void second_piece(const struct piece *p, unsigned char *out) {
  *out = 0;
  if (p[1].len != 0) *out = p[1].data[0];
}
static const unsigned char some[2] = {7, 9};
static const struct piece full[2] = {{0, 0}, {some, 2}}, empty[2] = {{some, 2}, {0, 0}};
int main(int c, char **v) { unsigned char a, b; (void)c; (void)v; second_piece(full, &a); second_piece(empty, &b); return a == 7 && b == 0 ? 0 : 1; }
