You asked: "Prove that publish stores v and then sets ready to 1, and changes nothing else."

**I wrote the statement myself, from words of the library.** `listing` also names the claim text `Works` for this function. I did not use it. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**Proved in Lean.** From the first instruction there is a run of 4 instructions to the return address. The 8 bytes at x0 then hold v, the 4 bytes at x0 + 8 hold 1, and every other byte below 2^55 that the program can read is as before. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**Not proved: what other threads see.** This function has instructions that order its memory accesses for other threads. The theorem holds only if no other thread changes this memory during the call. It says nothing about the order that another thread sees. So it does not show that a thread that reads 1 in `ready` also reads v in `data`. That is what the release order in the C text is for.

**What the caller must supply.** x0 is a multiple of 8, and x0 + 16 is at most 2^55. The 8 bytes at x0 and the 4 bytes at x0 + 8 are ordinary memory, present, and the program can write them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. The code is in memory at its address with exactly the bytes named below. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run, x2 to x30, the stack pointer and the lower 128 bits of V0 to V31 are as before. The statement says nothing about x0 and x1. The function touches no other data. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** v is the 64 bits of x1. Both numbers are stored little-endian.

**Which code.** The 4 instructions of `publish` at 0x10000830 in publish.elf, sha256 201af34e84430f23d270b0cea640ce0625ed7dc89e13877544397fe4fa464ab1. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With x0 = 4096 and v = 0x1122334455667788, the 8 bytes at 4096 hold v at the end and the 4 bytes at 4104 hold 1. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.publish.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
