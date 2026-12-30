**CONDITIONAL on the function whose address stands in the variable `do_malloc`.** `cell` calls it to get new memory. The theorem assumes that it does what C says of `malloc`. The check has not looked which function the variable holds. If your program puts a function there that does something else, the theorem says nothing about the call.

You asked: "Prove that cell gives back a new int that holds v, or NULL if there is no memory."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** If the assumption holds, there is a run from the first instruction to the return address, and one of two things is true at its end.
- x0 is 0, and no new block is left.
- x0 is the address of a new block of 4 bytes, not 0, and `v` stands in it, the lowest byte first. The caller may use only these 4 bytes, even if the allocator has set aside more. It is the only new block that is left. It belongs to the caller now, who must free it.

The statement leaves open which of the two happens. It does not say that NULL comes only when there is no memory. It does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code of `cell` is not covered. Nothing is said about the number of steps, or about how often and with which arguments the function behind the variable is called. But a new block at the end comes from a call that asked for exactly 4 bytes.

**Not covered: a call before the variable is set.** If `do_malloc` holds 0, the theorem says nothing, not even that the function returns. `cell` does not check this. The program must call `set_malloc` first.

**What is assumed about the function behind the variable.** Meant is the address that stands in `do_malloc` when `cell` is called. It lies outside the code of `cell`; if somebody has put the address of `cell` itself there, the theorem says nothing. The function there comes back and answers NULL, or it gives the address of a block that nobody else uses, of at least the 4 bytes asked for. It may make system calls. What stands in the new block is unknown until `cell` writes to it. More is assumed, and the first point matters most:
- **The new memory is there at once.** Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case, not the exception.
- The heap is in order when `cell` is called. If the program has written past the end of a block before, or has freed one twice, the theorem says nothing.
- What was in memory before can still be read and used afterwards. Only the memory of the C library, `errno` too, and at most 4608 bytes below the stack pointer of the call have changed. I chose the number 4608; a smaller one assumes more. If the function is an allocator of your own, it may also change its own memory, but not `do_malloc`.
- x19 to x29, the stack pointer and the lower halves of v8 to v15 come back as before.

**What the caller must supply.** The stack pointer is a multiple of 16, and the 4640 bytes below it are free to use: 32 for `cell` and 4608 for the function that it calls. Neither they nor the variable share a byte with the memory of the C library. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. During the call no other thread, process, signal handler or device changes the code, the variable or the stack. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, `do_malloc` too, and all memory below 2^55 that could be read at the start, outside the 4640 bytes below the stack pointer and outside the memory of the C library. New blocks come out of that memory. Nothing is said about `errno`, x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15. `v` can stay in registers and on the old stack.

**How `v` is read.** It is the lower 32 bits of x0. The upper 32 bits don't count.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name `cell`, a call can run other code, and this theorem is not about it.

**Which code.** The 13 instructions of `cell` at 0x230 in the file cell.so, sha256 2316f0a7c8d4ec478f2120d49660d8af822f036e53c19e3711de2ff0b1096f03, built as [cell.c](../cell.c) says. The variable `do_malloc` is 8 bytes long; its address in this file stands in `hook` in Proof.lean. I read the file outside Lean. Lean compared the words with those in the theorem, and the address and size of the variable, and the place of the call. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With the file loaded at 2^31 and v = 7 all conditions hold together. This is a state of the library's model, not a measurement on a computer. A second theorem, `Example.gives_at_0`, shows for the same state that `cell` really comes to its call, asks for 4 bytes, and that a new block of this size fits into the allocator's memory there. Without it the result could be about an allocator that always answers NULL.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.cell.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint --variable do_malloc`, ended with `VERDICT: conditional`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
