/* Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o nums.elf nums.c tab.c */
/* Functions with numbers that call nothing and read a constant table. The example is `pick`. */
typedef unsigned int u32; typedef unsigned long u64;
struct S { u64 pos, cap; u32 kind, err; };
#define N __attribute__((noinline, noclone, noipa))
extern const int tab[16];
N u32 pick(u32 c) { return tab[c & 15]; }
N u32 five(u32 c) { return c == 5 ? 77 : tab[c & 15]; }
N u32 bare(u32 c) { return tab[c]; }
N u32 same(u32 c) { return tab[3]; }
N u32 both(const struct S *s, u32 c) { return tab[c & 15] + s->kind; }
volatile u32 keep = 1;
void _start(void) { static struct S s = {0, 4, 7, 0}; keep = pick(5) + five(5) + bare(2) + same(1) + both(&s, 3); for (;;); }
