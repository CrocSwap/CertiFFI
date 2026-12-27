You asked: "Prove that mark writes v into field a and w into field c, and changes nothing else."

**I wrote the statement myself, from words of the library.** `listing` also names the claim text `Works` for this function. I did not use it. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**Proved in Lean.** From the first instruction there is a run of 3 instructions to the return address. The 8 bytes at x0 then hold v, the 8 bytes at x0 + 16 hold w, and every other byte below 2^55 that the program can read is as before. That includes field b between them. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** x0 is a multiple of 8, and x0 + 24 is at most 2^55. The 8 bytes at x0 and the 8 bytes at x0 + 16 are ordinary memory, present, and the program can write them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. Nothing is asked about field b. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process writes it before the call or uses it after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run, x0 to x30, the stack pointer and the lower 128 bits of V0 to V31 are as before. The function touches no other data. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** v is the 64 bits of x1, w those of x2. Both are stored lowest byte first.

**Which code.** The 3 instructions of `mark` at 0x100007d0 in memory.elf, sha256 377d72caffb0fee0d43808080cc37cfbeceadf85bc09921d82e4672426416899. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With x0 = 4096, v = 0x11 and w = 0x22, the 8 bytes at 4096 hold 0x11 and the 8 bytes at 4112 hold 0x22 at the end. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.mark.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
