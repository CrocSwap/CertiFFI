#include <stdio.h>
#include <stdint.h>
int main(void){ uint64_t p=0xffffe3da51a8ULL, m=0; uint64_t x=p;
  __asm__ volatile("pacia %0, %1" : "+r"(x) : "r"(m));
  uint64_t y=p; __asm__ volatile("pacib %0, %1" : "+r"(y) : "r"(m));
  printf("pacia %016llx pacib %016llx\n",(unsigned long long)x,(unsigned long long)y); return 0; }
