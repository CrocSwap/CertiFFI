/* Built with gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 (Ubuntu 24.04, gcc 13.3.0). */
/* Our own example for the joint claim: a list of names and values, ended by an entry whose name is NULL. */
#include <string.h>
struct setting { const char *name; long value; };
/* The value of the first entry with this name, or 0 if there is none. */
__attribute__((noinline)) long setting_value(const struct setting *list, const char *name) {
  for (; list->name; list++)
    if (strcmp(list->name, name) == 0) return list->value;
  return 0;
}
static const struct setting settings[] = {{"width", 80}, {"height", 24}, {0, 0}};
int main(int c, char **v) { return c > 1 && setting_value(settings, v[1]) ? 0 : 1; }
