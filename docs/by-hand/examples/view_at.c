/* The library of the example `view_at`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now view_at.c -o view_at.so
   The bytes of the view begin at base + begin. base itself may point to memory of somebody else: nobody reads there. */
struct view { const unsigned char *base; unsigned begin, size; };
int view_at(const struct view *v, unsigned long i) { return i < v->size ? v->base[v->begin + i] : -1; }
