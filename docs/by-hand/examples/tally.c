/* gcc -O2 -fno-tree-vectorize -static -nostdlib -Wl,-Ttext-segment=0x10000000,-e,tally tally.c. Used in "A loop that walks with a pointer" in docs/by-hand/memory.md. */
unsigned long tally(const unsigned long *p, const unsigned long *end) {
    unsigned long a = 0;
    while (p < end) a += *p++;
    return a;
}
