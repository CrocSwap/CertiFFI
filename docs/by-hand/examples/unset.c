/* The program of the example `unset`. Linux may load it at any address.
   gcc -O2 -mbranch-protection=standard -fno-omit-frame-pointer -mno-omit-leaf-frame-pointer unset.c -o unset.elf
   Ubuntu 24.04 builds its own packages with these flags, too. */
#include <stdint.h>
#include <stdio.h>
struct ticket { int64_t id; };
__attribute__((noinline)) int unset(const struct ticket *t) { return t->id == -1; }
int main(void) {
  struct ticket a = {-1}, b = {7};
  printf("%d %d\n", unset(&a), unset(&b));
  return 0;
}
