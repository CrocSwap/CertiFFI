/* A message: one byte for its kind, one for how many numbers follow, then the numbers, 2 bytes each. */
#include <stdio.h>
#include <string.h>
struct reader { const unsigned char *at; unsigned left, taken; };

/* Takes the next number. 0 if there is none. */
__attribute__((noinline)) int take16(struct reader *r, unsigned *value, unsigned *count) {
    unsigned short v;
    if (r->left < 2) return 0;
    memcpy(&v, r->at, 2);
    r->at += 2;
    r->left -= 2;
    *value = v;
    *count += 1;
    return 1;
}

int main(void) {
    static unsigned char text[3000];
    unsigned long sum = 0;
    unsigned seen = 0;
    size_t end = 0;
    for (unsigned i = 0; end + 40 < sizeof text; i++) {      /* messages of different lengths, one behind the other */
        unsigned n = i % 7;
        text[end++] = i % 3;
        text[end++] = n;
        for (unsigned j = 0; j < 2 * n; j++) text[end++] = i + j;
        if (i % 3 == 0) text[end++] = 0;                     /* kind 0 ends with a zero byte */
    }
    for (size_t p = 0; p < end;) {
        unsigned kind = text[p], n = text[p + 1], value, unused = 0;
        struct reader r = { text + p + 2, 2 * n, 0 };
        if (kind == 0) while (take16(&r, &value, &seen)) sum += value;
        if (kind == 1) while (take16(&r, &value, &r.taken)) sum += value;   /* counts in the reader itself */
        if (kind == 2) while (take16(&r, &unused, &unused)) ;               /* skips, and wants neither number */
        p += 2 + 2 * n + (kind == 0);
    }
    printf("%lu %u\n", sum, seen);
    return 0;
}
