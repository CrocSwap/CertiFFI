You asked: "Prove that down adds the numbers from 1 to n. It calls itself."

**Only for n up to 100.** The theorem says nothing about a call with a larger n, not even that it returns. Each level of the recursion takes 16 bytes of stack, and the claim wants one fixed number that is enough for every call it covers, here 1,600. I chose the limit. A larger one needs a new check, and more stack from the caller.

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** For every load address that is a multiple of 4,096 and below 2^54 (Linux places programs far below that), and for every n from 0 to 100: from the first instruction there is a run to the return address, and x0 then holds 1 + 2 + ... + n, which is 0 for n = 0. n is all 64 bits of x0 at the start, unsigned. The run goes through all levels: no inner call is assumed. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The number of steps is not told, so nothing is said about how long it takes.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `down`, a call can run other code, and this theorem is not about it.

**What the caller must supply.** x0 is at most 100. The stack pointer is a multiple of 16, and the 16 * n bytes below it are free to use. That counts all levels together; for n = 0 nothing is needed. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes the code or these bytes. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 outside the 16 * n bytes below the stack pointer. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**Which code.** The 8 instructions of `down` at 0x818 in down.elf, sha256 8d694a51ae505fc27d0bb2bd10c7c82112905719f7acfaf4fdad42fce28c9cc2. In memory they lie at 0x818 plus the load address. The function is written in assembly, because gcc -O2 makes a loop of the C text. I read the file outside Lean, and Lean compared the words with those in the theorem. All places hold for this file only: after a new link they can change. A copy of the code elsewhere is not covered.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the stack are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With x0 = 100, 1,600 bytes of stack and the program loaded at 0x80000000 the function returns 5050. This is a state of the library's model, not a measurement on a computer. It shows that the conditions on the caller can hold together for this load address.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.down.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
