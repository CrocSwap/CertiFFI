/* Our own example for the joint claim: a call through a variable of the program. The program sets hook elsewhere, before it calls run. */
__attribute__((visibility("hidden"))) int (*hook)(int);
void set_hook(int (*f)(int)) { hook = f; }
int run(int x) { return hook(x) + 1; }
