/* The example `table_get`: a hash table with chains that is only read. Ubuntu 24.04, gcc 13.3.0, libc6-dev 2.39-0ubuntu8.9, in the folder of this file:
   gcc -O2 -static -no-pie -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 tails.c -o tails.elf */
#include <stdint.h>
/* 1. A list whose nodes each carry their own numbers. */
struct row { struct row *next; uint64_t n; uint64_t v[]; };
uint64_t rows_total(const struct row *r) {
    uint64_t s = 0;
    for (; r; r = r->next)
        for (uint64_t i = 0; i < r->n; i++) s += r->v[i];
    return s;
}

/* 2. A hash table with number keys: an array of links to chains. */
struct entry { struct entry *next; uint64_t key, value; };
struct table { uint64_t count; struct entry *slot[]; };
uint64_t table_get(const struct table *t, uint64_t key, uint64_t none) {
    for (const struct entry *e = t->slot[key % t->count]; e; e = e->next)
        if (e->key == key) return e->value;
    return none;
}
int main(int c, char **v) {
    static struct { struct row r; uint64_t v[2]; } a = {{0, 2}, {3, 4}};
    static struct entry e = {0, 1, 2};
    static struct { struct table t; struct entry *s[1]; } b = {{1}, {&e}};
    (void)v;
    return (int)(rows_total(&a.r) + table_get(&b.t, (uint64_t)c, 0));
}
