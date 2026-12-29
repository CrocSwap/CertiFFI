# program-map.py: every function of a program file, and every place where one hands over to another
    python3 -I program-map.py PROGRAM.elf FUNCTIONS.tsv CALLS.tsv
It needs Python 3, and `readelf`, `objdump` and `addr2line` for AArch64: under the names with `aarch64-linux-gnu-` in front if they exist, else under the short names. The script reads the instructions itself and compares them with the output of `objdump`. If the two differ, it stops and writes nothing. The program must have its symbols (not stripped); file names are there only if it was built with `-g`.

**Why.** Whoever divides a program among several authors needs the list of the functions first. Take it from the program file, not from the C text and not by hand: in one trial a function was missing from a list made by hand, so nobody wrote a contract for it, and the call to it had nothing to fit.

**FUNCTIONS.tsv**, one line for each function
- `function`: its name. If several functions of the file have the same name, the address stands behind it: `common@0x820`. `instructions`: its length. `file`: the C file.
- `hands over`: places in it that hand over to another function. `is called`: places in this program that call it or jump to it by name, so not calls through a pointer.
- `address taken`: `yes` means that the script has found a place that makes or stores a pointer to it, so it can also be called where no name stands. `no` means only that the script has found none. A function with `is called` 0 and `address taken` no can be an entry point, or unused, or called in a way that the script doesn't see. Don't leave it out for that reason alone.
- `other names`: names at the same address.

**CALLS.tsv**, one line for each place
- `caller`, `place` (number of the instruction in the caller, the first is 0), `address`.
- `kind`: `call` (BL); `jump` (B or a conditional branch into another function: usually the called one then returns to the caller's caller); `pointer` (BLR); `jump-pointer` (BR; also the BR of a `switch`); `loop to its own start`: a jump; a function that calls itself with BL stands under `call`.
- `to`, `home`: `own` is in this file; `library` is reached through the linkage table; `chosen at the start`: a function like `memcpy` in a static program, of which the start-up code chooses one version for this processor: `to` names the function that chooses, and the versions have `address taken` yes; `pointer`: the target isn't known from the file.
- Lines with `#` at the end: functions whose address is taken, and by whom.

**Look at these first.** `NOT CLEAR` and `UNKNOWN`: the script doesn't know who owns the instruction or where it goes. `own, not at its start`: a branch into the middle of another function. Each of them needs a person.

**What it does not do.** It doesn't say which function a pointer calls. Inlined functions aren't there: the list is about the program file, and it changes with the compiler's options. It reads only the section `.text`: calls that stand in `_init` or `_fini` aren't in the list.
