You asked: "Prove that room returns n + n / 8 + 13, as compiled with branch protection."

**The tool refuses this function, because it signs its return address (`paciasp`, `autiasp`).** So this is a proof by hand. None of the library's claim texts has a place for the conditions that such a proof needs. I took the text `Claim.Frame` and added two conditions. You agreed to it in plain words before I proved it. I also wrote the model, `n + n >>> 3 + 13#64`; in Lean this means n + (n >>> 3) + 13. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** From the first instruction there is a run of 8 instructions to the return address. X0 then holds n + n / 8 + 13, with n / 8 rounded down and the sum cut to 64 bits. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**Two conditions come from the signing. The tool checks neither of them.**
- The chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the system nor the firmware stops these instructions. I tested no computer for this.
- The return address is an ordinary one: all bits above the address space of the program are 0.

Lean has proved that the instructions of `room` leave the signing key alone. If an interrupt or a signal stops the call, the system must give the function its key back. The theorem does not cover such a call.

**What it does not say.** It does not show that the protection protects. A changed return address is not always caught, and what happens after a failed check depends on the chip.

**What the caller must supply.** The stack pointer is a multiple of 16 and at most 2^55. The 16 bytes below it are ordinary memory, present, and the program can write them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x2 to x30, the stack pointer and the lower 128 bits of V0 to V31 are as before. The code overwrites x1, and the theorem says nothing about its value. Memory outside the 16 bytes of the stack is unchanged. Nothing is said about what these 16 bytes hold, about the condition flags and about the upper bits of the SVE registers.

**How the values are read.** n is the 64 bits of x0, without a sign.

**Which code.** The 8 instructions of `room` at 0x100007f0 in signed.elf, sha256 31d3580430d9d82f84d801919a23cdfe5b3664429f9fb8cd9ce7bd564efc917b. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With n = 1000 the function returns 1138, on a machine of the model where signing is switched on. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.room.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
