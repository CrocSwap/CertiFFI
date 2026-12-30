You asked: "Prove that take4 returns the number in the four bytes from p + i on, lowest byte first, sets marks[2], marks[3], marks[5] and marks[6] to 0, and touches nothing else."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** After `take4(p, i, marks)` the result is the number whose lowest byte is `p[i]` and whose highest byte is `p[i + 3]`. `marks[2]`, `marks[3]`, `marks[5]` and `marks[6]` are 0; `marks[0]`, `marks[1]`, `marks[4]` and `marks[7]` are as before. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**Three addresses that need not be multiples.** Instruction 0 (0x218), `ldr` with an index register, reads 4 bytes at `p + i`. Instruction 1 (0x21c), `strh`, writes 2 bytes at `marks + 2`, and instruction 2 (0x220), `sturh`, writes 2 bytes at `marks + 5`. One of these two addresses is always odd. The theorem holds for these instructions in ordinary memory and with alignment checking off, as Linux sets it for programs. Such a load or store need not be one single access. The theorem speaks of the memory when the function ends; what somebody else reads there in between, it does not say.

**What the caller must supply.** From `p` on there are as many bytes as you like, at least `i + 4`: also the bytes before `p[i]` must be there, for the statement speaks of an array that begins at `p`. The function is not told how many there are. `i` is read as 64 bits without a sign. From `marks` on there are 8 bytes. All these bytes belong to the caller, lie below 2^55, may be read, and those at `marks` may be written, too. The two areas have no byte in common. Neither pointer must be a multiple of anything. During the call no other thread, signal handler or device changes the code or these bytes. A call with NULL is not covered. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 but the four bytes named above. Nothing is said about x0 to x18 except the result, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** The result is the lower 32 bits of x0. Nothing is said about its upper 32 bits.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `take4`, a call can run other code, and this theorem is not about it.

**Which code.** The 5 instructions of `take4` at 0x218 in the file take4.so, sha256 8d18a5c0b35056972dc7686b7d547875d53b45e6f99fa7e59980d629d2ac6dbc, built as [take4.c](../take4.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With the bytes 1 to 7 at 0x100000001, i = 2, and the bytes 11 to 18 at 0x100000ffd all conditions hold together. The result is 0x06050403, and the eight bytes are 11, 12, 0, 0, 15, 0, 0, 18 afterwards. The load begins at 0x100000003, no multiple of 4. The first store begins at 0x100000fff and crosses the end of a page of 4,096 bytes. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.take4.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
