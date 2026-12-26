You asked: "Prove that bytesum returns the sum of the 8 bytes of x, and that it never sets off the stack guard."

I wrote the model, and nobody else has checked that it says what you asked for. Please compare. The statement is `Claim.Guarded` of the library.

**Proved in Lean.** From the first instruction there is a run of 118 instructions to the return address, and x0 then holds the sum of the 8 bytes of x. This holds for every x. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. So "never" is shown only for this: for every x there is a run without interruption that returns and does not set off the guard.

**Stack guard.** `bytesum` checks the stack guard before it returns.

*Assumed at the call:*
- The 8 bytes at 0x1008fc58 (section .got) hold 0x1008dd50, the address of `__stack_chk_guard`. These are the bytes in the program file.
- The 8 bytes at 0x1008dd50 can be read. They may hold ANY value.
- Nobody else changes these 16 bytes while `bytesum` runs (another thread, a signal handler). This is the same condition as for every other table that is read.
- They lie apart from the stack of `bytesum` and from everything that it may write.

*Proved, for every value of the guard and for every call that meets the conditions:*
- `bytesum` gives the result of your model. The result and the fields of your structs do not depend on the guard.
- When `bytesum` checks the guard, the copy on the stack still has the value of the guard, so the check succeeds and `__stack_chk_fail` is not called.

*Not checked:*
- that the guard is random or secret;
- that no copy of it stays behind, in the stack or in a register. One does stay in the stack, below the caller's stack pointer.
- This result says nothing about calls that are interrupted.

I looked up 0x1008dd50 and the bytes at 0x1008fc58 in the program file myself. Neither Lean nor the check command has compared these bytes with the file. The theorem does not name 0x1008dd50. It holds for every address, a multiple of 8, that the slot can hold.

**What the caller must supply besides that.** x is in x0. SP is a multiple of 16, at least 32 and at most 2^55. The 32 bytes below SP are ordinary memory, present, and the program can write them. What they hold does not matter. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry, and the program can't read the page-table entries that lead to them. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run, SP and x4 to x30 are as before, and so are the lower 128 bits of V0 to V31. All memory below 2^55 that the program can read is as before, except for the 32 bytes below the caller's SP. The theorem says nothing about what these bytes hold afterwards, and the function does not clear them. x0 holds the result. The theorem says nothing about x1 to x3, the condition flags and the upper bits of the SVE registers.

**How the values are read.** Byte 0 is the lowest byte of x. Each byte counts from 0 to 255. The sum is at most 2040, so it is never cut.

**Which code.** The 35 instructions of `bytesum` at 0x100007f0 in guard.elf, sha256 2185f2eeb51db18fd0f360ae00d1fe11b3980488731800c4fa760c305ea8127f. I read the file outside Lean, and Lean compared the words with those in the theorem. The program was linked with `-static -no-pie`, at 0x10000000. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code, the stack, the slot and the guard are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, no debugger is active, and the program does not use madvise(MADV_DONTNEED). I tested no computer against that list.

**Example.** With x = 0x0807060504030201, SP = 8192 and the guard 0x1122334455667788 the run returns 36, and SP is as before. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.bytesum.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
