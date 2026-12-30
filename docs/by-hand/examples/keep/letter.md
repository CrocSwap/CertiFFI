**CONDITIONAL on the function behind f.** `keep` calls the function whose address its caller passes in x2. Nobody has proved what that function does. The theorem assumes it. If the assumption is false for a call that `keep` makes, the theorem says nothing about that call of `keep`.

You asked: "Prove that keep copies the double to `*to`, even if f changes `*from`."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**What is assumed about f.** I wrote this description; nobody has compared it with the code of any function. f comes back to the instruction behind the call, without a system call and without an interrupt on the way. In memory it changes at most `*from` and the 512 bytes below the stack pointer of the call. **So it must not change `*to`,** also not to the value that is there already in between: the description does not allow a write there. I chose the 512; a smaller number assumes more. x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables are as before, vector instructions stay usable, and FPCR is 0 again when f returns. That d8 is kept matters here: `keep` holds the number in d8 while f runs. Many small functions of a program fit this description. A function that prints or gets memory does not: it can make a system call and changes other memory.

**Proved in Lean.** From the first instruction there is a run to the return address. The 8 bytes at `to` are then those that stood at `from` when `keep` was entered. They are copied bit for bit, so a NaN keeps its bits and -0 stays -0. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The theorem does not tell whether or how often f is called. The number of steps is not told, so nothing is said about how long it takes.

**Nothing is said about `*from` afterwards.** f may have written any 8 bytes there.

**`from` and `to` must not overlap.** The theorem does not cover a call in which the 8 bytes at `from` and the 8 bytes at `to` share a byte, so also not `keep(p, p, f)`. A call in which one of the three pointers is NULL is not covered either.

**What the caller must supply.** x0 is `from`, x1 is `to`, x2 the address of f. This address lies outside the code of `keep`: for a call that passes `keep` itself the theorem says nothing. The 8 bytes at `from` can be read and written, the 8 bytes at `to` can be written, and both end at or below 2^55. The stack pointer is a multiple of 16. The 544 bytes below it are free to use, 32 for `keep` and 512 for f, and neither `*from` nor `*to` lies in them. FPCR is 0, as Linux starts a program. The code is in memory with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30, the stack pointer and the lower halves of v8 to v15 are as before, and all memory below 2^55 outside `*from`, `*to` and the 544 bytes below the stack pointer. FPCR is 0. Nothing is said about x0 to x18, the flags, FPSR and the rest of the vector registers.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096 below 2^54. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If another loader is used, or if another file takes over the name `keep`, a call can run other code, and this theorem is not about it.

**Which code.** The 12 instructions of `keep` at 0x5a0 in keep.so, sha256 69ea8f76e257ce13298da1ba77920270447ed17824f698b43d42919d26710f8d. I read the file outside Lean. Lean compared the words with those in the theorem, and the place of the call, 0x5b8, with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list. Nothing is shown about time.

**Example.** The file is loaded at 0, and a NaN with extra bits stands at `from`. The function behind x2 is a single `ret`. Then the same NaN stands at `to`. In this state the call of f really happens. This is a state of the library's model, not a measurement on a computer. It shows that the conditions and the assumption can hold together. It does not show that your f behaves as assumed.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.keep.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `CHECKED, CONDITIONAL … NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
