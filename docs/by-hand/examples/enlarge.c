/* The program of the example enlarge. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   F="-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-tree-vectorize -fno-stack-protector -fno-pic -mbranch-protection=none -fno-optimize-sibling-calls"
   for p in START BOX HELPERS; do gcc $F -D$p -c enlarge.c -o $p.o; done
   gcc -static -nostdlib -no-pie -Wl,--build-id=none,-Ttext-segment=0x10000000 -o enlarge.elf START.o BOX.o HELPERS.o
   Its helpers grow and drop hand out and take back blocks from a small pool of our own. Nothing is proved about them: the check says ASSUMED. */
struct box { unsigned char *text; unsigned long len, cap; };
/* ASSUMED. Room for `want` bytes. 0: no memory, nothing has changed. 1: the first `len` bytes stand in a new block at b->text, and cap is `want`. The old block is gone. */
int grow(struct box *b, unsigned long want);
/* ASSUMED. Gives the block at b->text back, if there is one. */
void drop(struct box *b);
#ifdef BOX
/* The checked function. Its second call takes back the block that the first one gave. */
int enlarge(struct box *b) {
  if (!grow(b, 64))
    return 0;
  return grow(b, 128) != 0; /* so that the call isn't the last instruction */
}
/* The other three are there for statements that the check must accept or refuse. They have no proof. */
int add(struct box *b, unsigned char c) {
  if (b->len == b->cap && !grow(b, b->cap + 64))
    return 0;
  b->text[b->len++] = c;
  return 1;
}
void clear(struct box *b) {
  drop(b);
  b->text = 0;
  b->len = b->cap = 0;
}
int reset(struct box *b) {
  drop(b);
  b->text = 0;
  b->len = b->cap = 0;
  return grow(b, 64) != 0;
}
#endif
#ifdef HELPERS
static struct { unsigned char used[4]; _Alignas(16) unsigned char block[4][256]; } pool;
static unsigned char *take(unsigned long n) {
  if (n > 256) return 0;
  for (int i = 0; i < 4; i++)
    if (!pool.used[i]) { pool.used[i] = 1; return pool.block[i]; }
  return 0;
}
static void give(unsigned char *p) {
  for (int i = 0; i < 4; i++)
    if (p == pool.block[i]) pool.used[i] = 0;
}
int grow(struct box *b, unsigned long want) {
  unsigned char *p = take(want);
  if (!p) return 0;
  for (unsigned long i = 0; i < b->len; i++) p[i] = b->text[i];
  give(b->text);
  b->text = p;
  b->cap = want;
  return 1;
}
void drop(struct box *b) { give(b->text); }
#endif
#ifdef START
int enlarge(struct box *b); int add(struct box *b, unsigned char c); void clear(struct box *b); int reset(struct box *b);
void _start(void) {
  struct box b = {0, 0, 0};
  if (enlarge(&b) && add(&b, 'a') && reset(&b)) clear(&b);
  for (;;) ;
}
#endif
