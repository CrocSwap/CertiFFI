#include <string.h>
#include <stdlib.h>
/* Our own three examples for the joint claim: one call of strcmp, of strchr, of memcmp. */
__attribute__((noinline)) int same_text(const char *a, const char *b) { return strcmp(a, b) == 0; }
__attribute__((noinline)) int has_char(const char *s, int c) { return strchr(s, c) != 0; }
__attribute__((noinline)) int less_bytes(const void *a, const void *b, size_t n) { return memcmp(a, b, n) < 0; }
int main(int argc, char **argv) {
  if (argc < 4) return 9;
  return same_text(argv[1], argv[2]) + 2 * has_char(argv[1], atoi(argv[3])) + 4 * less_bytes(argv[1], argv[2], (size_t)atoi(argv[3]) % 3);
}
