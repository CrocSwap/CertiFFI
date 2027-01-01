/* SPDX-License-Identifier: Apache-2.0 */
/* The address of a function as a number: stored, compared, handed on. */
#include <stdlib.h>
struct entry { long count; int (*call)(int); };
__attribute__((noinline)) static int next_one(int x) { return x + 1; }
__attribute__((noinline)) int by_size(const void *a, const void *b) { const long *x = a, *y = b; return (*x > *y) - (*x < *y); }
void store(struct entry *e) { e->call = next_one; }
int is_next(int (*f)(int)) { return f == next_one; }
int guess(int (*f)(int), int x) { return f == next_one ? next_one(x) : f(x); }
void sort(long *a, unsigned long n) { qsort(a, n, 8, by_size); }
int (*pick(int n))(int) { return n ? next_one : 0; }
void *behind(void) { return (char *)next_one + 4; }
unsigned code_of(void) { return *(volatile unsigned *)next_one; }
int jump(int x) { int (*volatile f)(int) = next_one; return f(x); }
