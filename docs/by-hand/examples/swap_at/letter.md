You asked: "Prove that swap_at puts v at place i of the array and returns what stood there, and that it touches nothing else."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** For an array of n elements of 32 bits and a place i below n, `swap_at(p, i, v)` returns the element that stood at place i. Afterwards v stands there, and every other element is as before. From the first instruction there is a run to the return address with this result. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**The length n is yours.** The function gets no length, and it checks none. The theorem holds for every n that you choose, as long as i is below it. The first place is 0.

**Not covered: i at or behind the end of the array.** Then the theorem says nothing, not even that the function returns. The code reads and writes there all the same, so such a call can change other data of your program. The caller must see to it that i is below n.

**What the caller must supply.** `p` is a multiple of 4. All n elements belong to the caller and may be read and written. The array lies below 2^55. The stack pointer is a multiple of 16; no byte of the stack is used. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. During the call no other thread, signal handler or device changes the code or the array. The return address is in x30, is below 2^55 and lies outside the code. A call with NULL as `p` is not covered.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 but the one element. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**How the values are read.** `i` is x1, all 64 bits, without a sign: a negative number of the caller counts as a very large one, and is not covered. `v` is the lower 32 bits of x2; the upper 32 bits don't count. The result is the lower 32 bits of x0; nothing is said about the upper ones.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `swap_at`, a call can run other code, and this theorem is not about it.

**Which code.** The 4 instructions of `swap_at` at 0x260 in the file swap_at.so, sha256 65acad847811a2516581e7464f2bf2dc820f304380d5094859582a5c15a71379, built as [swap_at.c](../swap_at.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With the array 1, 2, 3, 4, 5, i = 2 and v = 9 all conditions hold together. The result is 3, and the array is 1, 2, 9, 4, 5. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.swap_at.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
