/* The library of the example `read6`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now read6.c -o read6.so
   unsigned read6(const unsigned char *p): the number in the first two bytes plus the number in the next four, lowest byte first, as in the head of a packet. p may be any address.
   In assembly, for gcc writes these two loads only inside longer functions: each moves the pointer behind what it has read. */
__asm__(".text\n.global read6\n.type read6, %function\nread6:\n\tldrh w1, [x0], #2\n\tldr w2, [x0], #4\n\tadd w0, w1, w2\n\tret\n.size read6, .-read6\n");
