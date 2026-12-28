/* own example, not a real program: an index of 32 bits, without a sign (uxtw) and with one (sxtw) */
struct items { unsigned count; unsigned long *item; };
unsigned long nth(const struct items *l, unsigned i) { return i < l->count ? l->item[i] : 0; }
unsigned long nth_signed(const struct items *l, int i) { return i >= 0 && (unsigned)i < l->count ? l->item[i] : 0; }
void _start(void) { for (;;) ; }
