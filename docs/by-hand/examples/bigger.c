// gcc -O2 -static -no-pie -Wl,-Ttext-segment=0x10000000 bigger.c -o bigger.elf
__attribute__((noinline)) int bigger(double a, double b) { return a > b; }
int main(void) {
    volatile double x = 3.0, y = 2.0, nan = __builtin_nan("");
    return !(bigger(x, y) == 1 && bigger(y, x) == 0 && bigger(x, x) == 0 && bigger(nan, y) == 0 && bigger(x, nan) == 0);
}
