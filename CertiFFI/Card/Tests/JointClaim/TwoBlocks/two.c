/* Built with: gcc -O2 -fno-builtin -fno-stack-protector -ffixed-x18 -fno-asynchronous-unwind-tables -nostdlib -static -no-pie -Wl,-Ttext=0x10000000 two.c stubs.c -o two.elf */
void *malloc(unsigned long);
void free(void *);
_Noreturn void stop(void);
void *two(unsigned long n)
{
    void *p = malloc(n);
    if (!p)
        stop();
    void *q = malloc(n);
    if (!q)
        stop();
    free(q);
    return p;
}
