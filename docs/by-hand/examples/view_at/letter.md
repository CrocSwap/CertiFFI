You asked: "Prove that view_at returns byte i of the view, and -1 if i is not below its size, and that it changes nothing."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** If `i < v->size`, the result of `view_at(v, i)` is byte i of the view, a number from 0 to 255. Otherwise it is -1. The bytes of the view begin at the address `v->base` + `v->begin`. No memory below 2^55 is changed. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**Where the bytes begin.** `v->begin` is read as 4 bytes without a sign, as it stands at the call, and counts bytes. `v->base` need not point to memory of yours: because of the view the theorem asks nothing of the bytes between `v->base` and the first byte of the view. If the struct lies there, its own conditions still hold for it, and the function reads it. The function touches nothing else there. In the example below the page of `v->base` is not even mapped. A call in which `v->base` + `v->begin` + `v->size`, added without wrapping, is more than 2^55 is not covered. So a `base` that was computed below 0 and stands near 2^64 is not covered.

**What the caller must supply.** `v` is a multiple of 8. The 16 bytes of the struct and the `v->size` bytes of the view belong to the caller, may be read and lie below 2^55. They may share bytes, for nothing is written. `v->base` may be NULL only if `v->size` is 0. `i` may be any number of 64 bits. During the call no other thread, signal handler or device changes the code, the struct or the view. A call with NULL as `v` is not covered. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55. Nothing is said about x0 to x18 except the result, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** `base` is 8 bytes at 0, `begin` 4 bytes at 8, `size` 4 bytes at 12. The result is the lower 32 bits of x0; -1 is 0xffffffff there. Nothing is said about the upper 32 bits.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `view_at`, a call can run other code, and this theorem is not about it.

**Which code.** The 10 instructions of `view_at` at 0x260 in the file view_at.so, sha256 043ef9287d75e8aa8740faf95467ce6f845bc7be10d623b0ef96c19969b2b7b2, built as [view_at.c](../view_at.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With `base` = 0x90000000, `begin` = 0x70000015 and `size` = 3, the bytes 97, 98, 99 at 0x100000015 and i = 1 all conditions hold together. The result is 98. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.view_at.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
