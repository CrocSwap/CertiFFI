/* The program of the examples size_of, length_of and copy_size. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -static -no-pie -nostdlib -fno-stack-protector -mbranch-protection=none -fno-inline -fno-ipa-cp -fno-ipa-ra -fno-ipa-icf -fno-ipa-sra -fno-ipa-pure-const -fno-ipa-modref -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 lent.c -o lent.elf
   Nothing is proved about its helpers find and make: the check says ASSUMED. */
#define OUT __attribute__((noinline, noclone))
typedef unsigned long u64;
struct name { u64 length, hash; };
struct item { u64 key; struct name *name; int size, used; struct item *next; };
struct box { struct item *first; u64 count; };

/* ASSUMED. The item with this key, or NULL. It was there before. */
OUT struct item *find(struct box *b, u64 key) { struct item *p = b->first; while (p && p->key != key) p = p->next; return p; }
/* ASSUMED. A new block of so many bytes, or NULL when none is left. */
static u64 pool[8], taken;
OUT u64 *make(u64 bytes) { if (bytes > sizeof pool - taken) return 0; u64 *p = pool + taken / 8; taken += (bytes + 15) & ~15ul; return p; }

/* The size of the item, or -1. */
OUT int size_of(struct box *b, u64 key) { struct item *p = find(b, key); return p ? p->size : -1; }
/* The length of its name, or 0. */
OUT u64 length_of(struct box *b, u64 key) { struct item *p = find(b, key); if (!p || !p->name) return 0; return p->name->length; }
/* A new block with the size and the key, or NULL. The item is read after the block is there. */
OUT u64 *copy_size(struct box *b, u64 key) { struct item *p = find(b, key); if (!p) return 0; u64 *q = make(16); if (!q) return 0; q[0] = (unsigned)p->size; q[1] = key; return q; }

void _start(void) {
  static struct name n = {5, 9}; static struct item i = {1, &n, 24, 0, 0}; struct box b = {&i, 1};
  u64 *c = copy_size(&b, 1);
  u64 bad = size_of(&b, 1) != 24 | size_of(&b, 2) != -1 | length_of(&b, 1) != 5 | !c || c[0] != 24 || c[1] != 1 || copy_size(&b, 2) != 0;
  register u64 x0 __asm__("x0") = bad; register u64 x8 __asm__("x8") = 93; __asm__ volatile("svc 0" :: "r"(x0), "r"(x8)); __builtin_unreachable();
}
