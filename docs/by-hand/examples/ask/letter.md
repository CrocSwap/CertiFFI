**CONDITIONAL on the function behind f.** `ask` ends with a jump to the function whose address its caller passes in x0. Nobody has proved what that function does. The theorem assumes it. If the assumption is false for a call that `ask` makes, the theorem says nothing about that call of `ask`.

You asked: "Prove that ask returns what f returns."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**What is assumed about f.** I wrote this description; nobody has compared it with the code of any function. f returns one double in d0. R is any property of a double that at least one double has, and every answer of f has it. The theorem holds for each such R. The description names no argument: if your f reads one, this theorem says nothing about how its answer depends on it. f comes back without a system call and without an interrupt on the way. In memory it changes at most the 512 bytes below the stack pointer. I chose the 512; a smaller number assumes more. x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables are as before, and FPCR is 0 again when f returns.

**Proved in Lean.** From the first instruction there is a run to the return address of `ask`, and d0 then holds a number for which R holds. For example, if f only ever answers with numbers from 0 to 1, then so does `ask`. That is how "returns what f returns" is written here: for every R that holds for all answers of f, R holds for the result. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The theorem does not tell whether or how often f is called. The number of steps is not told, so nothing is said about how long it takes.

**What the caller must supply.** x0 is the address of f and not NULL. The stack pointer is a multiple of 16, and the 512 bytes below it are free to use, all of them for f. FPCR is 0, as Linux starts a program. The code is in memory with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x29, the stack pointer and the lower halves of v8 to v15 are as before, and all memory below 2^55 outside the 512 bytes below the stack pointer. The statement does not say what x30 holds then: `ask` ends with a jump to f, and the calling convention does not promise that f leaves x30 as it was. FPCR is 0. Nothing is said about x0 to x18, the flags, FPSR and the rest of the vector registers, except the answer in d0.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096 below 2^54. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If another loader is used, or if another file takes over the name `ask`, a call can run other code, and this theorem is not about it.

**Which code.** The 2 instructions of `ask` at 0x5d0 in keep.so, sha256 69ea8f76e257ce13298da1ba77920270447ed17824f698b43d42919d26710f8d. I read the file outside Lean. Lean compared the words with those in the theorem, and the place of the jump, 0x5d4, with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list. Nothing is shown about time.

**Example.** The file is loaded at 0, and the function behind x0 is a single `ret`, which leaves d0 as it was. R is the property that every number has. In this state the jump to f really happens. This is a state of the library's model, not a measurement on a computer. It shows that the conditions and the assumption can hold together. It does not show that your f behaves as assumed.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.ask.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `CHECKED, CONDITIONAL … NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
