/* Only so that the program can be linked: nothing here is proved or run. */
char *next;
void *malloc(unsigned long n) { char *p = next; if (p) next = p + n; return p; }
_Noreturn void stop(void) { for (;;) __asm__ volatile (""); }
void _start(void) { }
void free(void *p)
{
    (void)p;
    __asm__ volatile("");
}
