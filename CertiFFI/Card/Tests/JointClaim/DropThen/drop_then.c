#include <stdlib.h>
/* Our own example for the joint claim: a call of free, then a jump through a pointer into the same file. The caller passes the address of twice. */
__attribute__((noinline)) long twice(long x) { return 2 * x; }
__attribute__((noinline)) long drop_then(void *old, long (*next)(long), long x) { free(old); return next(x); }
