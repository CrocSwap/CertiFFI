/* Raises *n by one and returns it. If *n is the largest int, it stops at a brk. */
int next(int *n) {
  if (*n == __INT_MAX__) __builtin_trap();
  return ++*n;
}
#ifdef MAIN
void _start(void) { int n = 1; next(&n); for (;;) ; }
#endif
