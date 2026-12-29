#include <stdlib.h>
#include <string.h>
/* Our own example for the joint claim: a record that may begin at any byte. Its first two bytes hold its size, these two included (lowest byte first); behind them stands a text that ends with a zero byte. */
__attribute__((noinline)) unsigned long record_size(const unsigned char *p) { unsigned short n; memcpy(&n, p, 2); return n; }
/* The number that the text stands for, as strtod reads it; 0 if there is no text. */
__attribute__((noinline)) double record_number(const unsigned char *p) {
  if (record_size(p) < 3) return 0;
  return strtod((const char *)p + 2, 0);
}
int main(int argc, char **argv) { return argc > 1 ? (int)record_number((const unsigned char *)argv[1]) : 0; }
