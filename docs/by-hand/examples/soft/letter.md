**CONDITIONAL on step and __errno_location.** `soft` calls both. Nobody has proved what their code does. The theorem assumes it. If an assumption is false for a call that `soft` makes, the theorem says nothing about that call of `soft`.

You asked: "Prove that soft returns what step returns, and that it turns errno 13 into 1 if step failed, and leaves any other errno alone."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**What is assumed about step.** I wrote this description; nobody has compared it with the code of `step`. It reads the lower 32 bits of x0 and may make system calls. It comes back, with one of two answers: 0, and `errno` is as before; or -1, and `errno` is a number from 1 to 4095. That it leaves `errno` alone when it succeeds is part of the assumption: the C standard promises it for few functions. In memory it changes at most the C library's own memory and 32 bytes below the stack pointer of the call. I chose the 32; a smaller number assumes more. x19 to x29, the stack pointer and the lower halves of v8 to v15 are as before. Memory that could be used before can still be used.

**What is assumed about __errno_location.** It comes back with the address of `errno` in x0, makes no system call and leaves `errno` alone. Outside the C library's own memory it changes nothing, also no byte below the stack pointer. It keeps x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables. About other registers nothing is assumed.

**Proved in Lean.** From the first instruction there is a run to the return address. `step` is called exactly once, with the `fd` of the caller. The theorem does not tell whether or how often `__errno_location` is called. If `step` answers 0, the result is 0 and `errno` is as at the start. If `step` answers -1, the result is -1, and `errno` is what `step` left there, but 1 if that was 13. The theorem says that there is such a run. It does not say that every run goes this way. In the instructions of `soft` itself no interrupt, page fault or signal is covered. The number of steps is not told, so nothing is said about how long it takes. For a call in which `step` waits for ever, the theorem says nothing.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `soft`, `step` or `__errno_location`, a call can run other code, and this theorem is not about it.

**What the caller must supply.** Any `fd`, any value of `errno`. The stack pointer is a multiple of 16, and the 64 bytes below it are free to use: 32 for `soft` and 32 for `step`. `errno` is four bytes in the memory of the C library; the 64 bytes do not lie in that memory. The code is in memory with exactly the bytes named below. Linux may move the whole file by any multiple of 4096 below 2^54. During the call no other thread, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 that could be read at the start, outside the 64 bytes below the stack pointer and outside the C library's own memory. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**How the values are read.** `fd` is the lower 32 bits of x0, the result too; the upper 32 bits of the result are not told. -1 is 0xffffffff.

**What Linux does.** Nothing is shown about it: not that the system call is made, nor what happens to the file behind `fd`.

**Which code.** The 18 instructions of `soft` at 0x840 in the file soft, sha256 41666ba45b52d696b1ed382e85bab2928e788de9bce259e9c4bbce79e50d6483. Linux may load the file at any address. I read the file outside Lean. Lean compared the words with those in the theorem, and the places of `step` (0x7f0, called at 0x84c) and `__errno_location` (0x7e0, called at 0x868 and 0x878) with the assumptions. Both stand in this file and are our own small ones; nothing is proved about them. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** With `fd` 3 and `errno` 0 the conditions on the caller hold together. This is a state of the library's model, not a measurement on a computer. It does not show that the code of `step` behaves as assumed.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.soft.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
