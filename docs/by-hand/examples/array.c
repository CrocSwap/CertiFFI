/* Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -nostdlib -static -Wl,-z,separate-code array.c -o array.elf */
/* array.c: an array whose start and length stand in fields of a struct. The length has 32 bits; a second number stands right behind it. */
typedef unsigned long u64; typedef unsigned int u32;
struct list { const u32 *item; u32 count, room; };
__attribute__((noinline)) u64 sum(const struct list *l) { u64 r = 0; for (u32 i = 0; i < l->count; i++) r += l->item[i]; return r; }
void _start(void) { for (;;); }
