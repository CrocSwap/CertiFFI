/* Calls a function of somebody else, then counts for this thread. gcc 13.3 makes the program file with the sha256 in Code.lean by:
   gcc -O2 -DMAIN -static -nostdlib -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -mbranch-protection=none -o noted.elf noted.c note.c */
__thread int depth;
void note(void);
int noted(void) { note(); return ++depth; }
#ifdef MAIN
void _start(void) { noted(); noted(); noted(); for (;;) ; }
#endif
