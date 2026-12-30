/* The library of the example `cell`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now -Wl,--build-id=none cell.c -o cell.so
   New memory comes from a function whose address stands in a variable. The program that loads the library sets it with `set_malloc`. */
__attribute__((visibility("hidden"))) void *(*do_malloc)(unsigned long);
void set_malloc(void *(*f)(unsigned long)) { do_malloc = f; }
int *cell(int v) { int *p = do_malloc(4); if (p) *p = v; return p; }
