/* The program of the examples `keep` and `ask`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 -shared -fPIC keep.c -o keep.so
   With -mbranch-protection=standard, as Ubuntu builds its packages, gcc writes other code, and these proofs do not fit it. */
/* keep: the double stays in d8 while f runs. f may change *from, so the compiler cannot read it again. */
void keep(const double *from, double *to, void (*f)(void)) { double x = *from; f(); *to = x; }
/* ask: the last act is a jump to f. Its answer in d0 is our answer. */
double ask(double (*f)(void)) { return f(); }
int main(void) { return 0; }
