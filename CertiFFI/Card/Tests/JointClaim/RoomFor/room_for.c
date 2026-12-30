/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim: a function that calls functions of its own program, which Lean knows, and an allocator, which it does not know.
   room_for(s) = malloc(strlen(s) + 1). room_for calls size; size calls strlen and ends with a jump to plus_one; plus_one returns into room_for.
   lost_room is the WRONG program: its size_only jumps 4 bytes further, behind the add, so the block is one byte too small. */
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
__attribute__((noinline)) unsigned long length(const char *s) { return strlen(s); }
__attribute__((noinline)) void *block(unsigned long n) { return malloc(n); }
char *room_for(const char *s);
char *lost_room(const char *s);
#define OUTER(name, inner) \
  ".global " name "\n.type " name ",%function\n" name ":\n" \
  "  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  bl " inner "\n  bl block\n  ldp x29, x30, [sp], #16\n  ret\n.size " name ", .-" name "\n"
#define SIZE(name, next) \
  ".global " name "\n.type " name ",%function\n" name ":\n" \
  "  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  bl length\n  ldp x29, x30, [sp], #16\n  b " next "\n.size " name ", .-" name "\n"
__asm__(".text\n.p2align 2\n" OUTER("room_for", "size") OUTER("lost_room", "size_only")
  SIZE("size", "plus_one") SIZE("size_only", "plus_one + 4")
  ".global plus_one\n.type plus_one,%function\nplus_one:\n  add x0, x0, #1\n  ret\n.size plus_one, .-plus_one\n");
int main(int argc, char **argv) { char *p = room_for(argc > 1 ? argv[1] : "abcd"); printf("%d\n", p != 0); free(p); return 0; }
