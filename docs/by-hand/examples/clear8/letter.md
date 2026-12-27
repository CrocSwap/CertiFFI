You asked: "Prove that clear8 sets the whole struct to zero and changes nothing else."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `WorksVector` of the library.

**Proved in Lean.** From the first instruction there is a run of 4 instructions to the return address. After it, all 64 bytes of the struct at `p` are 0. A second theorem in the same file, `every_run`, says that every run without interruption ends so. The command `check` does not show the second one. A call that an interrupt, a page fault or a signal stops is not covered.

**Vector registers.** The function clears the struct through q0. The theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything. A function that calls this one and keeps something in another vector register over the call is not covered.

**What the caller must supply.** x0 (`p`) is not 0 and is a multiple of 8, and the struct ends at or below 2^55. Its 64 bytes are present, ordinary memory and writable. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. Lean does not know whether the struct was freed. Nothing is asked about its old contents. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process uses it before or after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x0 to x30 and the stack pointer are as before, and so is every byte outside the struct that the program can read. The function touches no data outside the struct. Nothing is said about the condition flags.

**What it does not say.** If the struct held secret data before, it is gone from these 64 bytes. Whether copies of it lie elsewhere is not shown.

**How the values are read.** Eight numbers of 64 bits, at 0, 8 and so on up to 56, lowest byte first.

**Which code.** The 4 instructions of `clear8` at 0x10000830 in clear.elf, sha256 c090d30e7b18766dacf8d02aa0c6d4fc8862b79c6b0efa51011e52067fa47725. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. I looked up in the declaration that `clear8` returns nothing.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** `p` = 0x100000000, each of the 64 bytes is 0xff before the call, and vector instructions may run. This is a state of the library's model, not a measurement on a computer. It meets all conditions of the theorem, so they can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.clear8.result` and `OpenDoor.clear8.every_run`, with the axioms propext, Classical.choice and Quot.sound. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
