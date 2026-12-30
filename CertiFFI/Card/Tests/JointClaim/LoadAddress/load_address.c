/* gcc -O2 -mbranch-protection=none -fno-stack-protector -nostdlib -static -no-pie -Wl,--build-id=none -Wl,-Ttext=0x10000000 -Wl,-e,given load_address.c -o load_address.elf */
typedef unsigned long number;
number twice(number x);
__asm__(".text\n.p2align 2\n.global twice\n.type twice,%function\ntwice:\n  add x0, x0, x0\n  ret\n.size twice, .-twice\n");
__attribute__((noinline, noclone)) number given(number x, number (*f)(number)) { return f(x) + 1; }
