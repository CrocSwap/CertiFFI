/* own example, not a real program: arrays behind a struct that may be NULL, read, written, and handed on (BL and tail jump).
   gcc -O2 -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 -o null_array.elf null_array.c */
struct vec { unsigned long *data; unsigned long len; };
struct box { const struct vec *v; };
struct rwbox { struct vec *v; };

/* reads an array behind a struct that may be NULL */
__attribute__((noipa)) unsigned long get_first(const struct vec *v) {
    if (!v || !v->len) return 0;
    return v->data[0];
}

/* non-null callee: reads an array behind a non-null struct */
__attribute__((noipa)) unsigned long get_first_nn(const struct vec *v) {
    return v->len ? v->data[0] : 0;
}

/* writes an array behind a struct that may be NULL */
__attribute__((noipa)) unsigned long bump_first(struct vec *v) {
    if (!v || !v->len) return 0;
    v->data[0] += 1;
    return v->data[0];
}

/* BL (both or null), nested or null struct */
unsigned long box_first_plus(const struct box *b) {
    if (!b) return 0;
    return get_first(b->v) + 1;
}

/* BL (caller or null, callee non-null: there_v) */
unsigned long checked_first_plus(const struct vec *v) {
    if (!v) return 0;
    return get_first_nn(v) + 1;
}

/* tail jump (caller or null, callee non-null: there_v) */
unsigned long checked_first_jump(const struct vec *v) {
    if (!v) return 0;
    return get_first_nn(v);
}

/* tail jump (caller non-null, callee or null: Hand.some) */
unsigned long nn_to_null(const struct vec *v) {
    return get_first(v);
}

/* BL (both or null, writable rwArray) */
unsigned long rwbox_bump_plus(struct rwbox *b) {
    if (!b) return 0;
    return bump_first(b->v) + 1;
}

void _start(void) { for (;;) ; }
