You asked: "Prove that read6 returns the number in the first two bytes plus the number in the next four, wherever in memory the six bytes begin, and that it changes nothing."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** For any six bytes at `p`, `read6(p)` returns the number in the first two bytes plus the number in the next four, both with the lowest byte first. The sum is taken modulo 2^32: if it doesn't fit into 32 bits, the upper part is lost. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**`p` may be any address.** Two instructions read more than one byte, and the theorem does not say that their addresses are multiples of the size that is read: instruction 0 (0x218), `ldrh`, 2 bytes, and instruction 1 (0x21c), `ldr`, 4 bytes. It holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Such a load need not be one single access.

**What the caller must supply.** The six bytes may be read and lie below 2^55. During the call nobody else changes them or the code: no other thread, signal handler or device. A call with NULL as `p` is not covered. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** The result is the lower 32 bits of x0; nothing is said about the upper ones.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `read6`, a call can run other code, and this theorem is not about it.

**Which code.** The 4 instructions of `read6` at 0x218 in the file read6.so, sha256 30bc3a66f7dcbcc97326fc63e0636dfd4179b48464bc4cfcf3697a9de1cd4cf5, built as [read6.c](../read6.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With the bytes 1, 2, 3, 4, 5, 6 at 0x100000fff all conditions hold together. That address is odd, the first load reads across the end of a page of 4,096 bytes, and the second load begins at an odd address, too. The result is 0x06050604. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.read6.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
