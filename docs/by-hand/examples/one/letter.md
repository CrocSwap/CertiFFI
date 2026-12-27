You asked: "Prove that one returns b and gives x19 and the stack pointer back as they were."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `Claim.Frame` of the library.

**Proved in Lean.** From the first instruction there is a run of 7 instructions to the return address. Then x0 is the number that x1 held at the start. The function computes a + b, keeps a on the stack and subtracts it again, all modulo 2^64. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**What the caller must supply.** The stack pointer is a multiple of 16 and at most 2^55. The 32 bytes below it are ordinary memory, present, and the program can write and read them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry. Nothing is asked about what they hold. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x1 to x30, with x19, and the stack pointer are as before. Outside the 32 bytes every byte that the program can read is as before, and the function touches no data there. What the 32 bytes hold afterwards is not stated. Nothing is said about the condition flags and the upper bits of the SVE registers.

**How the values are read.** a is the 64 bits of x0, b those of x1.

**Which code.** The 7 instructions of `one` in one.elf, at the address that this file gives for it, sha256 288601f9200a903c73e6202e9cde89c140e1129d8ef322ca575a93de2d5d2d13. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the stack are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With a = 9, b = 5, x19 = 111 and the stack pointer at 8192, x0 is 5 at the end, and x19 is 111. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.one.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
