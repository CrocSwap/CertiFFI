/* own example, not a real program: a loop whose counter counts bytes.
   gcc -O2 -fno-tree-vectorize -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o d4832/bytes/item_bytes.elf mc/tools/open_door/testdata/item_bytes/item_bytes.c */

__attribute__((noipa)) long xor_sum_bytes(const long *a, const long *b, long n) {
    long acc = 0;
    for (int i = 0; i < n; i++) {
        acc += a[i] ^ b[i];
    }
    return acc;
}

void _start(void) { for (;;) ; }
