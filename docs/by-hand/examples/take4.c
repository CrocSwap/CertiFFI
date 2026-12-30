/* The library of the example `take4`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now take4.c -o take4.so
   unsigned take4(const unsigned char *p, unsigned long i, unsigned char *marks): the number in the four bytes from p + i on, lowest byte first; it sets
   marks[2], marks[3], marks[5] and marks[6] to 0. p + i and marks may be any addresses.
   In assembly, for gcc writes these three instructions only inside longer functions: a load with an index register, and two stores of two bytes. */
__asm__(".text\n.global take4\n.type take4, %function\ntake4:\n\tldr w3, [x0, x1]\n\tstrh wzr, [x2, #2]\n\tsturh wzr, [x2, #5]\n\tmov w0, w3\n\tret\n.size take4, .-take4\n");
