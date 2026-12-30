/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example: a helper that MAY END THE PROGRAM. xmalloc gives a new block, or the program ends; it never answers NULL.
   The checked functions call it as a black box: nobody proves its code here. */
#include <stdio.h>
#include <stdlib.h>
struct node { struct node *next; unsigned long value; };
__attribute__((noinline, noclone)) void *xmalloc(size_t size) {
  void *p = malloc(size);
  if (!p) { fputs("no memory\n", stderr); exit(1); }
  return p;
}
/* Right: doesn't test for NULL, and needn't. */
__attribute__((noinline, noclone)) struct node *node_must(unsigned long value) {
  struct node *p = xmalloc(sizeof *p);
  p->next = NULL;
  p->value = value;
  return p;
}
/* Right: tests all the same. */
__attribute__((noinline, noclone)) struct node *node_tests(unsigned long value) {
  struct node *p = xmalloc(sizeof *p);
  if (!p) return NULL;
  p->next = NULL;
  p->value = value;
  return p;
}
/* WRONG 1: answers 41. A statement with 42 must be refused, although xmalloc may end the program. */
__attribute__((noinline, noclone)) long answer41(void) {
  unsigned long *p = xmalloc(16);
  *p = 0;
  return 41;
}
/* WRONG 2: writes where nothing is known, then asks for a size that nobody can give. */
__attribute__((noinline, noclone)) void writes_first(long *q) {
  *q = 1;
  xmalloc((size_t)1 << 60);
}
/* WRONG 3: runs for ever before the call. */
__attribute__((noinline, noclone)) void *never_calls(volatile long *q) {
  for (;;) __asm__ volatile("");
  return xmalloc(16);
}
int main(int argc, char **argv) {
  unsigned long v = argc > 1 ? strtoul(argv[1], 0, 0) : 7;
  struct node *a = node_must(v), *b = node_tests(v);
  long q = 0;
  if (argc > 2) writes_first(&q);
  if (argc > 3) never_calls(&q);
  printf("%lu %lu %ld\n", a->value, b->value, answer41());
  return 0;
}
