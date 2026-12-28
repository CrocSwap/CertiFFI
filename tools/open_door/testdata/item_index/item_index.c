/* own example, not a real program: a[n-1], a[i-1], a[i+1], a[n-1-i], downward pointer walk,
   indexed store, and signed loads.
   gcc -O2 -fno-tree-vectorize -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o d4832/item/item_index.elf mc/tools/open_door/testdata/item_index/item_index.c */

__attribute__((noipa)) long last_item(const long *a, int n) {
    if (n <= 0) return 0;
    return a[n - 1];
}

__attribute__((noipa)) long prev_item(const long *a, int n, int i) {
    if (i <= 0 || i > n) return 0;
    return a[i - 1];
}

__attribute__((noipa)) long next_item(const long *a, int n, int i) {
    if (i < 0 || n <= 1 || i >= n - 1) return 0;
    return a[i + 1];
}

__attribute__((noipa)) long rev_item(const long *a, int n, int i) {
    if (n <= 0 || i < 0 || i >= n) return 0;
    return a[n - 1 - i];
}

__attribute__((noipa)) long sum_down_ne(const long *a, int n) {
    if (n <= 0) return 0;
    const long *p = a + n;
    long acc = 0;
    do {
        acc += *--p;
    } while (p != a);
    return acc;
}

__attribute__((noipa)) long sum_down_end(const long *a, int n) {
    if (n <= 0) return 0;
    const long *p = a + n - 1;
    const long *end = a - 1;
    long acc = 0;
    do {
        acc += *p--;
    } while (p != end);
    return acc;
}

__attribute__((noipa)) void put_item(long *a, int n, int i, long v) {
    if (i < 0 || i >= n) return;
    a[i] = v;
}

__attribute__((noipa)) long sum_i32_signed(const int *a, int n) {
    long acc = 0;
    for (int i = 0; i < n; i++) {
        acc += a[i];
    }
    return acc;
}

void _start(void) { for (;;) ; }
