/* Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -nostdlib -static -Wl,-z,separate-code hand.c -o hand.elf */
/* hand.c: two functions that follow a pointer which stands in a struct. For the handbook 'a proof by hand'. */
typedef unsigned long u64; typedef unsigned int u32;
struct slot  { u64 pos, cap; u32 kind, err; };
struct queue { u64 len; struct slot *slot; u64 seen; };
__attribute__((noinline)) u64 ahead(const struct queue *q) { return q->len + q->slot->pos; }
__attribute__((noinline)) u64 touch(struct queue *q) { q->seen += 1; if (q->slot) { q->slot->err = 3; return q->slot->pos; } return 0; }
void _start(void) { for (;;); }
