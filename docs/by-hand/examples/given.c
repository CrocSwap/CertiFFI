/* The program of the example `given`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none given.c -o given.elf
   With -mbranch-protection=standard, as Ubuntu builds its packages, gcc writes other code, and this proof does not fit it. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long number;
/* gcc would write a shift for x + x. */
number twice(number x);
__asm__(".text\n.p2align 2\n.global twice\n.type twice,%function\ntwice:\n  add x0, x0, x0\n  ret\n.size twice, .-twice\n");
__attribute__((noinline, noclone)) number given(number x, number (*f)(number)) { return f(x) + 1; }
int main(int c, char **v) { printf("%lu\n", given(c > 1 ? strtoul(v[1], 0, 0) : 20, twice)); return 0; }
