You asked: "Prove that sum_ab returns a + b."

I wrote the model, and nobody else has checked that it says what you asked for. Please compare.

**Proved in Lean.** From the first instruction there is a run of 3 instructions to the return address, and x0 then holds a + b, cut to 64 bits. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** x0 is a multiple of 8 and not 0. All 16 bytes from x0 on are ordinary memory that is present and that the program can read, and they end at or below 2^55. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process writes it before or after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run, x2 to x30, the stack pointer, all memory below 2^55 that the program can read, and the lower 128 bits of V0 to V31 are as before. x0 holds the result. The code also overwrites x1, and the theorem says nothing about x1. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** a is the 8 bytes at x0 and b the 8 bytes at x0 + 8, both unsigned and little-endian. If the exact sum is 2^64 or more, 2^64 is subtracted.

**Which code.** The 3 instructions of `sum_ab` at 0x100007d0 in examples.elf, sha256 866917ca80bfd474524b3791f88e6ba09e6e2ae0d9a4fe008c75a9b515478536. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With a = 5 and b = 7 at address 4096 the result is 12. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.sum_ab.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
