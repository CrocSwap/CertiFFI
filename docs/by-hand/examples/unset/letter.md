You asked: "Prove that unset returns 1 if the id of the ticket is -1, and 0 otherwise. Linux loads the program at another address each time."

**The tool refuses this program, because it has no fixed address, and because the function signs its return address (`paciasp`, `autiasp`).** So this is a proof by hand. The claim text is the library's: `Claim.Memory.WorksSigned`, behind `Claim.Anywhere`. I wrote the model: 1 if the number is -1, otherwise 0. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** For every load address that is a multiple of 4,096 and below 2^54 (Linux places programs far below that): from the first instruction there is a run of 9 instructions to the return address. W0 then holds 1 if the 8 bytes at the address in x0 are the number -1, and 0 otherwise. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, if the loader takes another library of the same name, or if another file takes over the name `unset`, a call can run other code, and this theorem is not about it.

**Two conditions come from the signing. The tool checks neither of them.**
- The chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the system nor the firmware stops these instructions. I tested no computer for this.
- The return address is an ordinary one: all bits above the address space of the program are 0.

Lean has proved that the instructions of `unset` leave the signing key alone. If an interrupt or a signal stops the call, the system must give the function its key back. The theorem does not cover such a call.

**What it does not say.** It does not show that the protection protects. A changed return address is not always caught, and what happens after a failed check depends on the chip.

**What the caller must supply.** x0 is not NULL and a multiple of 8. The 8 bytes there are ordinary memory, present, end at or below 2^55, and the program can read them. The stack pointer is a multiple of 16 and at most 2^55. The 16 bytes below it are ordinary memory, present, and the program can write them. The program can read them at one address only, apart from tagged forms of that address. They hold no page-table entry, and they lie apart from the 8 bytes at x0 and from the code. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x1 to x30, the stack pointer and the lower 128 bits of V0 to V31 are as before. Memory outside the 16 bytes of the stack is unchanged, also the ticket. Nothing is said about what these 16 bytes hold, about the upper 32 bits of x0, about the condition flags and about the upper bits of the SVE registers.

**How the values are read.** The id is a number of 64 bits. The result is the 32 bits of w0.

**Which code.** The 9 instructions of `unset` at 0x920 in unset.elf, sha256 ed8be255247ff67952cc5d8b1d81f23c8bfddaa22bf1fb7d72775ccb4ea89a0a. In memory they lie at 0x920 plus the load address. I read the file outside Lean, and Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list. Nothing is shown about time.

**Example.** With the id -1 the function returns 1, on a machine of the model where signing is switched on and the program is loaded at 0x10000000. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together for this load address.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.unset.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
