/* Our own two examples for new memory in the joint claim. The library functions below stand in for the C library: small ones of our own; malloc and free are a pool of four blocks of 64 bytes. */
typedef unsigned long size_t;
size_t strlen(const char *s);
void *memcpy(void *to, const void *from, size_t n);
void *malloc(size_t n);
void free(void *p);
#define OWN __attribute__((noinline, used))
#ifdef COPY_TEXT
/* WRONG: a copy of the text in new memory; nobody looks whether malloc gave NULL */
OWN char *copy_text(const char *s) { size_t n = strlen(s) + 1; char *p = malloc(n); memcpy(p, s, n); return p; }
#endif
#ifdef DROP_PAIR
struct pair { char *text; size_t length; };
/* gives back the text of a pair (it may be NULL) and the pair itself */
OWN void drop_pair(struct pair *p) { free(p->text); free(p); }
#endif
#ifdef LIBRARY
static struct { unsigned char used[4]; _Alignas(16) unsigned char block[4][64]; } pool;
OWN size_t strlen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
OWN void *memcpy(void *to, const void *from, size_t n) { char *t = to; const char *f = from; for (size_t i = 0; i < n; i++) t[i] = f[i]; return to; }
OWN void *malloc(size_t n) { if (n > 64) return 0; for (int i = 0; i < 4; i++) if (!pool.used[i]) { pool.used[i] = 1; return pool.block[i]; } return 0; }
OWN void free(void *p) { for (int i = 0; i < 4; i++) if (p == pool.block[i]) pool.used[i] = 0; }
#endif
#ifdef START
char *copy_text(const char *s); struct pair; void drop_pair(struct pair *p);
void _start(void) { struct { char *text; size_t length; } *p = malloc(16); if (p) { p->text = copy_text("abcd"); p->length = 4; drop_pair((struct pair *)p); }
  register long x8 __asm__("x8") = 93; register long x0 __asm__("x0") = 0; __asm__ volatile("svc 0" :: "r"(x8), "r"(x0)); for (;;) ; }
#endif
