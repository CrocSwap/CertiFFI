/* Our own example for a called function that is only described and that writes an array. */
/* Writes first, first + 1, ... (each modulo 256) to the n bytes from p on. */
__attribute__((noipa, visibility("hidden"))) void fill_from(unsigned char *p, unsigned long n, unsigned int first) {
  for (unsigned long i = 0; i < n; i++) p[i] = (unsigned char)(first + i);
}
/* The first and the last of n such bytes, added up; 0 if n is 0 or above 64. */
unsigned long ends(unsigned long n, unsigned int first) {
  unsigned char b[64];
  if (n == 0 || n > 64) return 0;
  fill_from(b, n, first);
  return (unsigned long)b[0] + b[n - 1];
}
