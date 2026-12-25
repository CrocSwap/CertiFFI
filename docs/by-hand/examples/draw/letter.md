You asked: "Prove that draw starts with seed, applies x := 5x + 1 count times, and returns the result."

I wrote the model, and nobody else has checked that it says what you asked for. Please compare.

**Proved in Lean.** From the first instruction there is a run to the return address, and x0 then holds the value after count rounds of x := 5x + 1, starting from seed. This holds for every seed and every count, also 0. The run takes 3 + 4 · count instructions. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** x0 is a multiple of 8 and not 0. All 16 bytes from x0 on are ordinary memory that is present and that the program can read, and they end at or below 2^55. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x2 to x30, the stack pointer, all memory below 2^55 that the program can read, and the lower 128 bits of V0 to V31 are as before. x0 and x1 are overwritten. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** seed is the 8 bytes at x0 and count the 8 bytes at x0 + 8, both unsigned and little-endian. Each round is computed modulo 2^64.

**Which code.** The 7 instructions of `draw` at 0x4007b0 in loops.elf, sha256 7a0c57c444034439ea5f9e15b257c5d6390d00356f018094e15a8d85e940399c. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem holds only for a processor and a system as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With seed = 5 and count = 3 at address 4096 the rounds give 26, 131 and 656. The run takes 15 instructions and returns 656. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.draw.correct`, with the axioms propext, Classical.choice and Quot.sound.
