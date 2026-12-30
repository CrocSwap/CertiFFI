/* Built with gcc -O2 -nostdlib -static -Wl,--build-id=none,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own two WRONG programs for an assumed function that may end the program (`mayEnd`), in assembly. Both do their wrong thing BEFORE they call it. So nothing that xmalloc does or leaves undone can excuse them. */
__asm__(".text\n"
  ".globl xmalloc\n .type xmalloc, %function\n xmalloc: mov x8, #93\n svc #0\n ret\n .size xmalloc, .-xmalloc\n"
  /* Runs for ever in front of the call: xzr is always 0. */
  ".globl spins\n .type spins, %function\n spins: cbz xzr, spins\n stp x29, x30, [sp, #-16]!\n mov x0, #16\n bl xmalloc\n ldp x29, x30, [sp], #16\n ret\n .size spins, .-spins\n"
  /* Writes to the address in x0, where the statement allows nothing, then asks for a block. */
  ".globl writes_first\n .type writes_first, %function\n writes_first: str xzr, [x0]\n stp x29, x30, [sp, #-16]!\n mov x0, #16\n bl xmalloc\n ldp x29, x30, [sp], #16\n ret\n .size writes_first, .-writes_first\n");
void *spins(void), *writes_first(long *);
void _start(void) { spins(); writes_first(0); }
