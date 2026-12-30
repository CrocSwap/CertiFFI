You asked: "Prove that clear2 sets have and next to 0 and touches nothing else."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** After `clear2(s)` the fields `have` and `next` are 0. `first` and `size` are as before, and so are the 4 bytes behind `next` that the compiler leaves unused. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**One store for two fields.** The compiler clears both fields with one instruction: instruction 0 (0x250), `stur`, 8 bytes, at `s` + 12. The theorem does not say that this address is a multiple of 8. For a struct that begins at a multiple of 8, as C asks for it, it never is one. The theorem holds for this store in ordinary memory and with alignment checking off, as Linux sets it for programs. Such a store need not be one single access. The theorem speaks of the memory when the function ends; what somebody else reads there in between, it does not say.

**What the caller must supply.** `s` is a multiple of 8. All 24 bytes of the struct belong to the caller, may be read and written and lie below 2^55. During the call no other thread, signal handler or device changes the code or the struct. A call with NULL as `s` is not covered. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 but the two fields. Nothing is said about x0 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** `first` is 8 bytes at 0, `size` 4 bytes at 8, `have` at 12 and `next` at 16. The function has no result.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `clear2`, a call can run other code, and this theorem is not about it.

**Which code.** The 2 instructions of `clear2` at 0x250 in the file clear2.so, sha256 7461c47f802af8b4c58e6a52a66f4ec94bddc3ebb3f1fcabfaca4a071018a060, built as [clear2.c](../clear2.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With the struct 7, 8, 9, 10 at 0x100000ff0 all conditions hold together. Afterwards it is 7, 8, 0, 0. The store begins at 0x100000ffc and crosses the end of a page of 4,096 bytes. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.clear2.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
