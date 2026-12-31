You asked: "Prove that pick_next returns twice the table entry for i, plus 1, and adds the entry to last."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** Let v be the entry of the table 3, 5, 7, 11 at the place `i & 3`. The result of `pick_next(i)` is 2 * v + 1, and `last` is larger by v than before. Both are computed modulo 2^32, for every i and every earlier content of `last`. No other memory below 2^55 is changed, except up to 16 bytes below the stack pointer. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**What the caller must supply.** `i` may be any number; only its lowest 2 bits count. 16 bytes below the stack pointer belong to the caller, may be read and written, and lie apart from the code, the table and `last`. The stack pointer is a multiple of 16. During the call no other thread, signal handler or device changes the code, the table, `last` or these 16 bytes. The code and the table are in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. The return address is in x30, is below 2^55 and lies outside the code. It is an ordinary address of a program: all bits above the address space are 0.

**The signed return address.** `pick_next` signs its return address at the start and checks it before it returns, as gcc on Ubuntu does. The theorem holds for a chip that signs with the method QARMA3. It is not about a chip that signs with QARMA5 or a method of its maker, nor about a system or a firmware that stops these instructions. See "Branch protection" in docs/MATRIX.md. That the signature protects against an attack is not proved.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all other memory below 2^55. Nothing is said about the 16 bytes below the stack pointer, x0 to x18 except the result, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** The table is 16 bytes at 0x5f8 in the file, four numbers of 4 bytes. `last` is 4 bytes; its address in the file stands at `last` in [Proof.lean](Proof.lean). The result is the lower 32 bits of x0. Nothing is said about the upper 32 bits. What `last` contains when the program starts is not said. `last` is `static`, but `seen` reads it, and other code of the same file could change it.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code or part of the table. If Linux starts another loader, or if another file takes over the name `pick_next`, a call can run other code, and this theorem is not about it.

**Which code.** The 17 instructions of `pick_next` at 0x590 and the 2 instructions of `twice` at 0x580 in the file pick_next.so, sha256 fba32e5d3509c07694e810b13cb821fb8a346708a45fb2dd77c2f110f42803f8, built as [pick_next.c](../pick_next.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With the file moved by 0x10000000, i = 6 and `last` = 0 all conditions hold together. The entry is 7, the result is 15, and `last` is 7 afterwards. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.pick_next.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
