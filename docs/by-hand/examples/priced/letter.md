**CONDITIONAL on rate.** `priced` calls `rate` at 0x100000b0. This proof assumes what `rate` does; it does not prove it. If the assumption is false for the call that `priced` makes, the theorem says nothing about that call of `priced`.

You asked: "Prove that priced returns the rate of the kind plus the count, if rate gives 3, 17, 5, 40, 11 and 29 for the kinds 0 to 5 and 0 for every other kind."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**What is assumed about rate.** The call that `priced` really makes comes back to the instruction behind the call, without a system call and without an interrupt on the way. Afterwards w0 holds 3, 17, 5, 40, 11 or 29 for the kinds 0 to 5, and 0 for every other kind. No byte of memory has changed, and `rate` uses no stack. x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables are as before.

**And one thing more: `rate` leaves x2 as it was.** The calling convention does not ask that of a function. The compiler has seen the code of `rate` and keeps `count` in x2 across the call, so the result rests on this, too. Without it, the code of `rate` would have to be proved as well. `check` has looked at the 8 instructions of `rate` in the file: none of them writes x2. That look is not a proof.

**Proved in Lean.** From the first instruction there is a run to the return address, and w0 then holds the rate of `kind` plus `count`, modulo 2^32: 24 for kind 1 and count 7. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The number of steps is not told, so nothing is said about how long it takes.

**What the caller must supply.** w0 holds `kind` and w1 holds `count`; every value of both is covered. The stack pointer is a multiple of 16 and at most 2^55, and the 16 bytes below it are free to use. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 outside the 16 bytes below the stack pointer. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**How the values are read.** `kind`, `count` and the result are the lower 32 bits of their registers, unsigned. Nothing is said about the upper half of x0.

**Which code.** The 7 instructions of `priced` at 0x100000d0 in priced.elf, sha256 b8b567e6593a825e71f75f2f8f50d58de909363390e59a8168e85ef02479ff74. The program is linked for fixed addresses. I read the file outside Lean. Lean compared the words with those in the theorem, and the address of `rate` and the one call to it, at 0x100000dc, with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** For kind 1 and count 7 the function returns 24. This is a state of the library's model, not a measurement on a computer. It shows that the conditions on the caller can hold together. It does not show that the `rate` of the program meets the assumption.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.priced.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
