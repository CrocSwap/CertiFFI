You asked: "Prove that ahead returns q->len + q->slot->pos."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `Works` of the library, with a second struct whose place is "where the field `slot` of the first one points". `Certified` contains it, together with the library's check of the statement and one call that meets every condition.

**Proved in Lean.** From the first instruction there is a run of 4 instructions to the return address. Then x0 is `len` of the struct at x0 plus `pos` of the struct at the address that `slot` held when the function was called, modulo 2^64. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** x0 and the address in `slot` are not 0, are multiples of 8, and each struct ends at or below 2^55. All 24 bytes of both structs are present, ordinary memory and readable, also the fields that the function does not look at. The two may overlap, because the function only reads. Lean does not know whether the second struct was freed. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process writes it before the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x2 to x30, the stack pointer and every byte that the program can read are as before. The function touches no data outside the two structs. x1 is overwritten, and the theorem says nothing about it. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** The first struct has 24 bytes: `len` at 0, `slot` at 8, `seen` at 16, each 64 bits. The second has 24 bytes: `pos` at 0 and `cap` at 8 with 64 bits, `kind` at 16 and `err` at 20 with 32 bits. Lowest byte first. The sum is cut to 64 bits.

**Which code.** The 4 instructions of `ahead` in hand.elf, at the address that this file gives for it, sha256 da7163a419cdc29a35559d205edd114a679a9965fe824804806256dc7ca3dd38. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** x0 = 0x100000000, `len` = 16, `slot` = 0x100000020, `pos` = 19. For this call the theorem gives 35. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.ahead.result` (`Works`) and `OpenDoor.ahead.Example.runs` (`Certified`), each with the axioms propext, Classical.choice and Quot.sound. The handbook's check command (`tools.open_door.check`) ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
