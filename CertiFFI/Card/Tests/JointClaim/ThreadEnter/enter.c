/* Each thread counts for itself how deep it is. */
__thread int depth;
__thread int other;
int enter(void) { return ++depth; }
#ifdef MAIN
void _start(void) { enter(); other = 1; for (;;) ; }
#endif
