/* Built with gcc -O2 -fPIC -shared -Wl,-z,relro,-z,now (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim: a library whose functions `more` and `last` call `twice` of the same library. Other files can see the name, so the compiler calls `twice` through the linker's stub:
   `more` with a `bl`, `last` with a `b` at its end. */
long twice(long x);
__asm__(".text\n.p2align 4\n.global twice\n.type twice,%function\ntwice:\n  add x0, x0, x0\n  ret\n.size twice, .-twice\n");
long more(long x) { return twice(x) + 1; }
long last(long x) { return twice(x + 1); }
long weak_one(long x) __attribute__((weak, noinline));
long weak_one(long x) { return x ^ 5; }
long uses_weak(long x) { return weak_one(x) + 1; }
