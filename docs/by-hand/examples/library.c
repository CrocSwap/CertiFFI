/* The programs of the examples put, fill and text_size. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   F="-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-tree-vectorize -fno-stack-protector -fno-pic -mbranch-protection=none"
   for p in START_PUT PUT COPY START_FILL FILL SET START_TEXT TEXT LENGTH; do gcc $F -D$p -c library.c -o $p.o; done
   L="-static -nostdlib -no-pie -Wl,--build-id=none,-Ttext-segment=0x10000000"
   gcc $L -o put.elf START_PUT.o PUT.o COPY.o; gcc $L -o fill.elf START_FILL.o FILL.o SET.o
   gcc $L -o text_size.elf START_TEXT.o TEXT.o LENGTH.o
   Their memcpy, memset and strlen stand in for the C library. Nothing is proved about them: the check says ASSUMED. */
typedef unsigned long size_t;
void *memcpy(void *to, const void *from, size_t n);
void *memset(void *to, int c, size_t n);
size_t put(char *to, const char *from, size_t n);
size_t fill(char *to, int c, size_t n);
size_t strlen(const char *s);
size_t text_size(const char *s);
#ifdef PUT
size_t put(char *to, const char *from, size_t n) { memcpy(to, from, n); return n; }
#elif defined FILL
size_t fill(char *to, int c, size_t n) { memset(to, c, n); return n; }
#elif defined COPY
void *memcpy(void *to, const void *from, size_t n) { char *t = to; const char *f = from; for (size_t i = 0; i < n; i++) t[i] = f[i]; return to; }
#elif defined SET
void *memset(void *to, int c, size_t n) { char *t = to; for (size_t i = 0; i < n; i++) t[i] = c; return to; }
#elif defined TEXT
size_t text_size(const char *s) { return s ? strlen(s) + 1 : 0; }
#elif defined LENGTH
size_t strlen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
#elif defined START_PUT
void _start(void) { char a[64], b[64]; put(a, b, 64); for (;;); }
#elif defined START_FILL
void _start(void) { char a[64]; fill(a, 7, 64); for (;;); }
#elif defined START_TEXT
void _start(void) { text_size("abcd"); for (;;); }
#endif
