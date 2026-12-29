#include <string.h>
/* Our own example for the joint claim: a record that may begin at any byte. Its first two bytes hold its size, these two included (lowest byte first). */
__attribute__((noinline)) unsigned long record_size(const unsigned char *p) { unsigned short n; memcpy(&n, p, 2); return n; }
/* The last two bytes of the record as a number; 0 if there is nothing behind the size. */
__attribute__((noinline)) unsigned long last_pair(const unsigned char *p) {
  unsigned long n = record_size(p);
  if (n < 4) return 0;
  unsigned short x; memcpy(&x, p + n - 2, 2); return x;
}
int main(int argc, char **argv) { return argc > 1 ? (int)last_pair((const unsigned char *)argv[1]) : 0; }
