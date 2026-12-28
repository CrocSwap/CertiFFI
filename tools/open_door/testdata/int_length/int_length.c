/* own example, not a real program: arrays with C int / unsigned lengths, store, BL, tail jump, and factor 2 * n.
   gcc -O2 -fno-tree-vectorize -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o int_length.elf int_length.c */

struct slice { const long *data; int len; };

/* sum over (const long *a, int n): 0 if n <= 0 */
__attribute__((noipa)) long sum_i32(const long *a, int n) {
    long s = 0;
    for (int i = 0; i < n; i++)
        s += a[i];
    return s;
}

/* sum over (const unsigned long *a, unsigned n): 0 if n == 0 */
__attribute__((noipa)) unsigned long sum_u32(const unsigned long *a, unsigned int n) {
    unsigned long s = 0;
    for (unsigned int i = 0; i < n; i++)
        s += a[i];
    return s;
}

/* store into an array with int length */
__attribute__((noipa)) void bump_i32(long *a, int n) {
    for (int i = 0; i < n; i++)
        a[i] += 1;
}

/* hand array on by BL */
long sum_i32_plus(const long *a, int n) {
    return sum_i32(a, n) + 1;
}

/* hand array on by tail jump (register length) */
long sum_i32_jump(const long *a, int n) {
    return sum_i32(a, n);
}

/* hand array on by tail jump (loaded from signed struct field into register) */
long slice_sum_jump(const struct slice *s) {
    return sum_i32(s->data, s->len);
}

/* factor 2 * n with signed int n */
__attribute__((noipa)) long sum_pairs_i32(const long *a, int n) {
    long s = 0;
    for (int i = 0; i < n; i++) {
        s += a[0] + a[1];
        a += 2;
    }
    return s;
}

void _start(void) { for (;;) ; }
