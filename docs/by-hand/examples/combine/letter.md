You asked: "Prove that combine does what its switch says, for every op."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** `combine(op, a, b)` returns `a + b` for op 0, `a - b` for 1, `a & b` for 2, `a | b` for 3, `a ^ b` for 4, `b` for 5, and `a` for every other op. Sums and differences are taken modulo 2^64. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**The jump.** For an op from 0 to 5 the code reads one of six bytes in the file, at 0x56c, and jumps to an address that it computes from it. Lean compared these bytes with the file. For each of them it is proved that the jump lands at the first instruction of the right case. Bytes behind the table are never used.

**Assumed, not proved: the pages of the six landing places are not guarded (BTI).** The code has no landing marks, so on a guarded page the jump would fail. The file is not marked for BTI, so Linux doesn't guard its pages by itself. If the program guards them later, the theorem says nothing.

**What the caller must supply.** Any `op`, `a` and `b`. The stack pointer is a multiple of 16; no byte of the stack is used. The code and the six bytes are in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. During the call no other thread, signal handler or device changes them. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** `op` is the lower 32 bits of x0; the upper 32 bits don't count. `a` and `b` are x1 and x2, the result is x0, all 64 bits.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `combine`, a call can run other code, and this theorem is not about it.

**Which code.** The 22 instructions of `combine` at 0x500 in the file libswitch.so, sha256 784e2a0c0a98c9395590484c2722d1a724258c3ae57491bea29d30194b138ebf, built as [switch.c](../switch.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With op 3, a = 10 and b = 3 all conditions hold together, and the result is 11. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.combine.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
