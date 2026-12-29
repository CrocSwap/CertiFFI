/* The library of the example `combine`. Linux may load it at any address. Ubuntu 24.04, gcc 13.3.0, in the folder of this file:
   gcc -O2 --param case-values-threshold=4 -fPIC -shared -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none,-z,relro,-z,now switch.c -o libswitch.so
   gcc makes a table of six bytes in .rodata of the switch, and a jump to an address in a register. Without the --param it does so only for larger switches. */
unsigned long combine(unsigned op, unsigned long a, unsigned long b) {
  switch (op) {
    case 0: return a + b;
    case 1: return a - b;
    case 2: return a & b;
    case 3: return a | b;
    case 4: return a ^ b;
    case 5: return b;
    default: return a;
  }
}
