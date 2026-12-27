**DRAFT. `check` accepted the proof on 27 December 2026, but with a library that is not the final one. Delete this line only after `check` has accepted it with the final library.**

You asked: "Prove that copy4 copies the struct and changes nothing else."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `WorksVector` of the library.

**Proved in Lean.** From the first instruction there is a run of 3 instructions to the return address. The 32 bytes at `to` then hold the four numbers that stood at `from` when the function was called. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**Vector registers.** `copy4` uses vector registers. The theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything, also copies of your data. If the data is secret, somebody has to clear them; the theorem does not say that this happens. A function that calls `copy4` and keeps something in another vector register over the call is not covered.

**What the caller must supply.** x0 (`to`) and x1 (`from`) are not 0 and are multiples of 8, and each struct ends at or below 2^55. The two structs may be the same one, and they may also overlap in part: this machine code reads everything before it writes. C itself allows `*to = *from` only if they are the same one or share no byte. The struct at `from` is present, ordinary memory and readable. The one at `to` is present, ordinary memory and writable. The program can read its bytes at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. Lean does not know whether one of them was freed. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. If another thread or process uses it before or after the call, it must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x0 to x30 and the stack pointer are as before, and so is every byte outside the struct at `to` that the program can read. The function touches no data outside the two structs. Nothing is said about the condition flags.

**How the values are read.** Four numbers of 64 bits at 0, 8, 16 and 24, lowest byte first.

**Which code.** The 3 instructions of `copy4` at 0x100008b0 in wide.elf, sha256 e845949908d11cff9a8d5117c6864e0be012711095629192832d395e77d411c0. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. I looked up in the declaration that `copy4` returns nothing.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list.

**Example.** `to` = 0x100000000, `from` = 0x100000020 with the numbers 10, 126, 3 and 4, and vector instructions may run. This is a state of the library's model, not a measurement on a computer. It meets all conditions of the theorem, so they can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.copy4.result`, with the axioms propext, Classical.choice and Quot.sound. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
