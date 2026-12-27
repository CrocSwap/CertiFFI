You asked: "Prove that read32 returns the 32-bit number at p, for every p."

**I wrote the statement myself, from words of the library.** You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**Proved in Lean.** From the first instruction there is a run of 2 instructions to the return address. x0 is then the number made of the four bytes at p: the byte at p is the lowest, the byte at p + 3 the highest. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** p is in x0 and may be ANY address, also an odd one. p + 4 is at most 2^55. The 4 bytes at p are ordinary memory, present and readable for the program. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process writes it before the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run, x1 to x30, the stack pointer, the lower 128 bits of V0 to V31 and every byte that the program can read at an address below 2^55 are as before. The function touches no other data. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** Four bytes, lowest first. The upper 32 bits of x0 are 0.

**Which code.** The 2 instructions of `read32` at 0x100007c0 in memory.elf, sha256 377d72caffb0fee0d43808080cc37cfbeceadf85bc09921d82e4672426416899. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With p = 4097 and the bytes 1, 2, 3, 4 there, the function returns 0x04030201. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.read32.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
