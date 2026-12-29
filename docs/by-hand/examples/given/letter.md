You asked: "Prove that given returns f(x) + 1. Our program passes the function twice as f."

**Only for calls that pass `twice`.** `given` calls whatever function its caller names in x1. This theorem is about calls in which x1 holds the address of `twice`, a function of the same file. For a call with any other pointer it says nothing, not even that `given` returns.

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** For every load address that is a multiple of 4,096 and below 2^54 (Linux places programs far below that): from the first instruction there is a run to the return address, and x0 then holds 2 * x + 1, modulo 2^64. x is the 64 bits of x0 at the start, and no value is excluded. `twice` is not assumed: Lean knows its two instructions, and the run goes through them. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The number of steps is not told, so nothing is said about how long it takes.

**Assumed, not proved: the page of `twice` is not guarded.** Linux can mark pages so that a call through a register may land only on a special instruction (BTI). `twice` does not begin with one. The check read that this file does not ask Linux for such pages. If the program guards the page itself, with mprotect and PROT_BTI, the theorem says nothing. A copy built with `-mbranch-protection=standard` is another file, and this result is not about it. With this assumption the library's theorems about interrupted runs don't apply either.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `given`, a call can run other code, and this theorem is not about it.

**What the caller must supply.** x1 holds the address of `twice`: 0x860 plus the load address. The stack pointer is a multiple of 16, and the 16 bytes below it are free to use. The code of both functions is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes the code or these 16 bytes. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 outside the 16 bytes below the stack pointer. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**Which code.** The 6 instructions of `given` at 0x870 and the 2 of `twice` at 0x860 in given.elf, sha256 8bc42b80cf56af46be37ddacf5d6a76bf4285519c7dc68c179d4a791b8bbdab0. In memory they lie at these places plus the load address. I read the file outside Lean, and Lean compared the words with those in the theorem. All places hold for this file only: after a new link they can change. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the stack are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With x0 = 20 and the program loaded at 0x80000000 the function returns 41. This is a state of the library's model, not a measurement on a computer. It shows that the conditions on the caller can hold together for this load address.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.given.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
