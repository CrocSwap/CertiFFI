/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example: malloc is called INSIDE a helper, and the helper is proved along with its caller.
   node_new(value): a new list node that holds `value` and has no successor; or NULL, and nothing is left behind. */
#include <stdio.h>
#include <stdlib.h>
struct node { struct node *next; unsigned long value; };
/* The helper: a new block whose first word is 0, or NULL. */
__attribute__((noinline, noclone)) void *fresh(size_t size) {
  unsigned long *p = malloc(size);
  if (p) *p = 0;
  return p;
}
__attribute__((noinline, noclone)) struct node *node_new(unsigned long value) {
  struct node *p = fresh(sizeof *p);
  if (!p) return NULL;
  p->value = value;
  return p;
}
/* WRONG 1: doesn't test for NULL. */
__attribute__((noinline, noclone)) struct node *node_untested(unsigned long value) {
  struct node *p = fresh(sizeof *p);
  p->value = value;
  return p;
}
/* WRONG 2: asks for 8 bytes and writes 16. */
__attribute__((noinline, noclone)) struct node *node_short(unsigned long value) {
  struct node *p = fresh(sizeof p->next);
  if (!p) return NULL;
  p->value = value;
  return p;
}
/* WRONG 3: gets a block, fills it and answers NULL all the same: the block is lost. */
__attribute__((noinline, noclone)) struct node *node_lost(unsigned long value) {
  struct node *p = fresh(sizeof *p);
  if (p) p->value = value;
  return NULL;
}
int main(int argc, char **argv) {
  unsigned long v = argc > 1 ? strtoul(argv[1], 0, 0) : 7;
  struct node *a = node_new(v), *b = node_untested(v), *c = node_short(v);
  printf("%d %lu %d %d\n", a && !a->next, a ? a->value : 0, b && c, node_lost(v) == NULL);
  return 0;
}
