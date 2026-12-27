/* log.c: a struct that points to an array, for the command `memory`. Ubuntu 24.04, gcc 13.3.0:
   gcc -O2 -nostdlib -static -Wl,-z,separate-code log.c -o log.elf */
typedef unsigned int u32; typedef unsigned long u64;
struct count { u32 n, last; };
struct log { struct count *full; u64 *buf; u64 *next; u32 cap; };
/* full: count it if somebody wants to know, return 0. Else append v, return 1. */
int log_put(struct log *l, u64 v) {
  if (l->next == l->buf + l->cap) { if (l->full) { l->full->n++; l->full->last = (u32)v; } return 0; }
  *l->next++ = v; return 1; }
/* add v to every element */
void log_add(struct log *l, u64 v) { for (u32 i = 0; i < l->cap; i++) l->buf[i] += v; }
void _start(void) { static u64 b[4]; static struct count c; struct log l = { &c, b, b, 4 }; log_put(&l, 1); log_add(&l, 2); for (;;) ; }
