You asked: "Prove that copy4_ok copies the struct, returns 0 and changes nothing else."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `WorksVector` of the library.

**Proved in Lean.** From the first instruction there is a run of 9 instructions to the return address, the 3 instructions of `copy4` among them. Then w0 is 0, and the 32 bytes at `to` hold the four numbers that stood at `from` when the function was called. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**The called function.** `copy4_ok` calls `copy4`. Nothing about `copy4` is assumed: it has a proof of its own, which was checked in the same way.

**Vector registers.** `copy4_ok` has no vector instruction itself, but `copy4` has. So the theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything, also copies of your data. If the data is secret, somebody has to clear them; the theorem does not say that this happens. A function that calls `copy4_ok` and keeps something in another vector register over the call is not covered.

**What the caller must supply.** x0 (`to`) and x1 (`from`) are not 0 and are multiples of 8, and each struct ends at or below 2^55. The two structs may be the same one, and they may also overlap in part: this machine code reads everything before it writes. C itself allows `*to = *from` only if they are the same one or share no byte. The struct at `from` is present, ordinary memory and readable. The one at `to` is present, ordinary memory and writable. The stack pointer is a multiple of 16 and at most 2^55, and the 16 bytes below it are present, ordinary memory and writable. These 16 bytes share no byte with the two structs. The program can read all these bytes at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. Lean does not know whether one of the structs was freed. The code of both functions is in memory at its addresses with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process uses it before or after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x1 to x30 and the stack pointer are as before, and so is every byte outside the struct at `to` and the 16 bytes of stack that the program can read. The function touches no data outside the two structs and these 16 bytes, where copies of x29 and x30 remain. Nothing is said about the condition flags, or about the upper half of x0.

**How the values are read.** Four numbers of 64 bits at 0, 8, 16 and 24, lowest byte first.

**Which code.** The 6 instructions of `copy4_ok` at 0x100008e0 and the 3 instructions of `copy4` at 0x100008b0 in wide.elf, sha256 9c20b44517733e8fd059553ac82898548d729d6f8f2472d6492f06fef0654cfd. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. I looked up in the declaration that `copy4_ok` returns an `int`.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** `to` = 0x100000000, `from` = 0x100000040 with the numbers 10, 126, 3 and 4, the stack pointer is 0x100000030, and vector instructions may run. This is a state of the library's model, not a measurement on a computer. It meets all conditions of the theorem, so they can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.copy4_ok.result`, with the axioms propext, Classical.choice and Quot.sound. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
