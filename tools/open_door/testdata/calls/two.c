/* own example, not a real program: two calls in one function */
struct counter { unsigned value; unsigned resets; };
struct both { struct counter c; unsigned long sum; };
__attribute__((noinline)) unsigned take(struct both *b) { unsigned v = b->c.value; b->c.value = 0; b->c.resets++; return v; }
__attribute__((noinline)) unsigned resets(const struct both *b) { return b->c.resets; }
unsigned long drain(struct both *b) { unsigned v = take(b); b->sum += v; return b->sum + resets(b); }
void _start(void) { for (;;) ; }
