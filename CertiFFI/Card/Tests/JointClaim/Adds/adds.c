/* Our own example for a called function that is only described and that UPDATES an array. */
/* Adds first, first + 1, ... (each modulo 256) to the n bytes from p on. */
__attribute__((noipa, visibility("hidden"))) void add_to(unsigned char *p, unsigned long n, unsigned int first) {
  for (unsigned long i = 0; i < n; i++) p[i] += (unsigned char)(first + i);
}
/* Clears a buffer of 8 bytes, lets add_to add to its first n bytes, and gives the first of them plus the last; 0 if n is 0 or above 8. */
unsigned long adds(unsigned long n, unsigned int first) {
  if (n == 0 || n > 8) return 0;
  unsigned char b[8] = {0};
  add_to(b, n, first);
  return (unsigned long)b[0] + b[n - 1];
}
