**CONDITIONAL on memcpy.** `put` calls memcpy at 0x10000100. Nobody has proved what the code at that address does. The theorem assumes it. If the assumption is false for a call that `put` makes, the theorem says nothing about that call of `put`.

You asked: "Prove that put copies n bytes and returns n."

I wrote the statement myself, from words of the library. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**What is assumed about memcpy.** Each call that `put` really makes comes back to the instruction behind the call, without a system call and without an interrupt on the way. Afterwards the n bytes at the target are those that stood at the source, and x0 is the target address. x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables are as before. No other byte has changed, except in the `room` bytes below the stack pointer of the call. That `room` is enough is part of the assumption. `room` stays open: the theorem holds for every multiple of 16 for which the assumption is true. Not all of this is in the C standard. For n = 0 it asks more than the standard promises: the call must go well then for any two pointers up to 2^55, also for NULL.

**Proved in Lean.** From the first instruction there is a run to the return address. x0 then holds n, and the n bytes at the target are those that stood at the source. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The number of steps is not known, so nothing is said about how long it takes.

**What the caller must supply.** x0 is the target, x1 the source, x2 the number n. The n bytes at the source are present and can be read, the n bytes at the target can be written, both end at or below 2^55, and the two areas share no byte. The stack pointer is a multiple of 16. The 32 + `room` bytes below it are free to use, and neither area lies in them; `room` is a multiple of 16. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 outside the target and outside the 32 + `room` bytes below the stack pointer. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**How the values are read.** n is all 64 bits of x2, unsigned. The bytes are copied one for one.

**Which code.** The 9 instructions of `put` at 0x100000d0 in put.elf, sha256 18c99d4080e9f8b781a97026a3526fd03c986c89c52cc357db3347cd8991436a. I read the file outside Lean. Lean compared the words with those in the theorem, and the address of memcpy and the one call to it, at 0x100000e0, with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. In a program that is linked dynamically the first call may run the loader. Then the assumption is false.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With the 4 bytes "ABCD" at 0x3000 and the target 0x1f80, the function returns 4 and "ABCD" stands at the target. In this state our own small memcpy stands at 0x10000100, not the one of put.elf. This is a state of the library's model, not a measurement on a computer. It shows that the conditions and the assumption can hold together. It does not show that the memcpy of the program meets the assumption.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.put.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
