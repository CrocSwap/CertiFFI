/* own example, not a real program: tail jumps with stack 0 and after saving x19.
   gcc -O2 -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o tail.elf tail.c */
struct vec { unsigned long *data; unsigned long len; };
struct box { const struct vec *v; };
struct count { unsigned n; };

__attribute__((noipa)) unsigned long first(const struct vec *v) { return v->len ? v->data[0] : 0; }
__attribute__((noipa)) void bump(struct count *c) { c->n += 1; }

/* stack 0: reads v from b and jumps straight into first */
unsigned long box_first(const struct box *b) { return first(b->v); }

/* stack 32: saves x19 across the call to bump, restores x19, x29, x30 and sp, then jumps into first */
unsigned long bump_first(struct count *c, const struct vec *v) { bump(c); return first(v); }

void _start(void) { for (;;) ; }
