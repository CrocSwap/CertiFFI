/* soft: works with `errno` after a call that may fail. The program brings its own __errno_location, as musl does.
   gcc -O2 -fPIE -pie -Wl,-z,now -fno-stack-protector -mbranch-protection=none -o soft soft.c
   `step` is only described in the statement of `soft`: it answers 0 and leaves errno alone, or it answers -1 and errno is 1 to 4095. */
static _Thread_local int mine;
__attribute__((noipa)) int *__errno_location(void) { return &mine; }

__attribute__((noipa)) int step(int fd)
{
    register long x8 asm("x8") = 82;             /* fsync */
    register long x0 asm("x0") = fd;
    asm volatile("svc 0" : "+r"(x0) : "r"(x8) : "memory");
    if (x0 < 0) { *__errno_location() = -x0; return -1; }
    return 0;
}

/* As step, but "permission denied" (13) becomes "not permitted" (1). */
int soft(int fd)
{
    int r = step(fd);
    if (r != 0 && *__errno_location() == 13) *__errno_location() = 1;
    return r;
}

int main(int argc, char **argv) { (void)argv; return soft(argc); }
