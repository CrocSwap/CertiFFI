/* The library of the example `clear2`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now clear2.c -o clear2.so
   gcc clears the two fields of 4 bytes with one store of 8 bytes, 12 bytes behind the start of the struct: that is never a multiple of 8. */
struct state { long first; int size, have, next; };
void clear2(struct state *s) { s->have = 0; s->next = 0; }
