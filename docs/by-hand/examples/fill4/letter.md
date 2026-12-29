You asked: "Prove that fill4 sets 4 * n numbers to 1 and changes nothing else."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `WorksVector` of the library.

**Proved in Lean, for every `n` that the conditions below allow.** From the first instruction there is a run to the return address. After it, each of the 4 * `n` numbers of 32 bits from `p` on is 1. The run has 5 + 3 * `n` instructions, and 2 if `n` is 0. Then nothing is written. A second theorem in the same file, `every_run`, says that every run without interruption ends so. The command `check` does not show the second one. A call that an interrupt, a page fault or a signal stops is not covered.

**`n` counts groups of four.** The function writes 16 * `n` bytes, not 4 * `n`. This follows from the C text, but it is easy to call it wrongly.

**Vector registers.** The function writes four numbers at once, from q0. The theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything. A function that calls this one and keeps something in another vector register over the call is not covered.

**What the caller must supply.** x0 (`p`) is a multiple of 4, and the array of 4 * `n` numbers ends at or below 2^55. Its bytes are present, ordinary memory, and writable. The program can reach them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry. Lean does not know whether the array was freed, or how long it really is: that `n` fits is up to the caller. The numbers may have any value before the call. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process uses it before or after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x2 to x30 and the stack pointer are as before, and so is every byte outside the array that the program can read. The function touches no data outside the array. Nothing is said about x0, x1 and the condition flags.

**How the values are read.** Numbers of 32 bits, one after the other, lowest byte first. In C they are `uint32_t`.

**Which code.** The 8 instructions of `fill4` at 0x10000830 in fill4.elf, sha256 4c7b266baa56d409ee741bc77a5754af5b7d6cc958e6fd8522eacaefb152e81c. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. I looked up in the declaration that `fill4` returns nothing.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** `p` = 0x100000000 and `n` = 2, each of the 32 bytes is 0xff before the call, and vector instructions may run. After 11 instructions the eight numbers are 1. This is a state of the library's model, not a measurement on a computer. It meets all conditions of the theorem, so they can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.fill4.result` and `OpenDoor.fill4.every_run`, with the axioms propext, Classical.choice and Quot.sound. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
