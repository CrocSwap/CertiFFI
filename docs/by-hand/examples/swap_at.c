/* The library of the example `swap_at`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now swap_at.c -o swap_at.so
   The function is not told how long the array is: only its caller knows that. */
int swap_at(int *p, unsigned long i, int v) { int old = p[i]; p[i] = v; return old; }
