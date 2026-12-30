You asked: "Prove that choose returns 10 or 20 and puts x into `last`."

**The answer is 10 or 20; the theorem doesn't say which.** `choose` calls `note`, and the claim about `note` that was used here says only that it answers 0 or 1. The code always answers 10 for an odd x and 20 for an even one. If you need that, ask for it: it takes a stronger claim about `note`.

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** From the first instruction there is a run to the return address. x0 then holds 10 or 20, and the variable `last` holds x. x is the 64 bits of x0 at the start, and no value is excluded. `note` is not assumed: its claim is proved in `NoteProof.lean`, for exactly these bytes. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops this code is not covered. The number of steps is not told, so nothing is said about how long it takes.

**What the caller must supply.** The stack pointer is a multiple of 16, and the 32 bytes below it are free to use. The variable `last`, 8 bytes at 0x10091988, lies apart from them. The variable and the 32 bytes are ordinary memory, present, and the program can write and read them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry. The code of both functions is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes the code, the variable or these 32 bytes. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x2 to x30 and the stack pointer are as before, and all memory below 2^55 outside `last` and the 32 bytes below the stack pointer. Nothing is said about x1, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15, which are as before.

**Which code.** The 9 instructions of `choose` at 0x10000850 and the 8 of `note` at 0x10000830 in choose.elf, sha256 765e46ce520ca3ea91ac63c85aafb09f1d0e8093d62967806ca9e069f46d20f9. The program is linked for fixed addresses and built as [choose.c](../choose.c) says. I read the file outside Lean, and Lean compared the words with those in the theorem. All addresses hold for this file only: after a new link they can change. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code, the variable and the stack are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list.

**Example.** With x0 = 21, the stack below 0x2000 and `last` = 0 all conditions hold together. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.choose.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
