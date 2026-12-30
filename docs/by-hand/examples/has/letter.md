You asked: "Prove that has(p, number) returns 1 if an item of the list holds this number and 0 if none does, for a list of any length, and that it changes nothing."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** Follow the pointers `next` from `p` up to the 0 pointer. If one of these items holds `number`, `has(p, number)` returns 1, else 0. For an empty list, `p` = NULL, it returns 0. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes. It depends on where the number stands in the list.

**The list must end.** A list that runs in a circle is not covered. If the number stands in none of its items, the function would never come back.

**What the caller must supply.** Each item is 16 bytes, begins at a multiple of 8, may be read and lies below 2^55: `next` in the first 8 bytes, `number` in the next 8. This holds for every item up to the 0 pointer, also for those behind the one that is found. I took these places from the C text and did not compare them in Lean. During the call nobody else changes the items or the code: no other thread, signal handler or device. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55, so the list, too. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** All 64 bits of `number` are compared. The result is the lower 32 bits of x0; nothing is said about the upper ones.

**Which code.** The 11 instructions of `has` at 0x10000870 in the file has.elf, sha256 fd57264e6e72436ef7d7f5daa4f07d59e25463cc54cade0bcac1d690e50ee632, built as [has.c](../has.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With three items at 0x100000000 that hold 7, 9 and 11, the second in the list standing last in memory, and `number` = 9, all conditions hold together. The result is 1. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.has.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
