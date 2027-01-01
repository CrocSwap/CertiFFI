#include <stdio.h>
#include <unistd.h>
extern char **environ;
int say(int n) { return fprintf(stderr, "bad number %d\n", n); }        /* hands the pointer on */
FILE *which(int n) { return n ? stderr : stdout; }                         /* returns it */
int flush_out(void) { return fflush(stdout); }
char *first_env(void) { return environ[0]; }                                /* reads what it points to */
int put(int c) { return putc_unlocked(c, stdout); }                         /* reads and writes the FILE itself */
static int own = 5; int shown = 7;                                          /* our own variables */
int mine(void) { return own++; }
int visible(void) { return shown; }                                         /* its own, but others may put theirs in its place */
