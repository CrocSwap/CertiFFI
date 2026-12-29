/* Our own example: a function that gives back a block of its caller. gcc -O2 -fPIC -shared -o drop.so drop.c */
struct box { int tag; void *data; };
void drop(const struct box *b, void (*release)(void *)) { release(b->data); }
