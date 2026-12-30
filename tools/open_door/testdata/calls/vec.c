/* own example, not a real program: a called function gets an array in a register, or behind a field of a struct.
   The proof of wipe fits the program that gcc makes with -O2 -fno-ipa-ra -fno-optimize-sibling-calls */
struct vec { unsigned long *data; unsigned long len; };
__attribute__((noinline)) unsigned long first(const struct vec *v) { return v->len ? v->data[0] : 0; }
__attribute__((noinline)) void clear(unsigned long *a, unsigned long n) { if (n) a[0] = 0; }
unsigned long twice(const struct vec *v) { return 2 * first(v); }
unsigned long wipe(const struct vec *v, unsigned long *a, unsigned long n) { clear(a, n); return first(v); }
void _start(void) { for (;;) ; }
