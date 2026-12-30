**CONDITIONAL on malloc.** `node_new` gets its memory from `fresh`, and `fresh` calls `malloc`. Nobody has proved what the code of `malloc` does. The theorem assumes it. If the assumption is false for a call of `node_new`, the theorem says nothing about that call. `fresh` is not assumed: Lean knows its instructions, and the run goes through them.

You asked: "Prove that node_new returns a new node that holds the value and has no successor, or NULL, and then nothing is left behind."

**What the theorem does not say: that a node comes whenever `malloc` gives memory.** A function that always answers NULL would fit the statement, too.

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** From the first instruction there is a run to the return address, and one of two things is true at its end.
- x0 is 0, and no new block is left.
- x0 is the address of a new block, not 0 and a multiple of 16. The block has 16 bytes: `next`, which is NULL, and `value`, which is the 64 bits of x0 at the start. It is the only new block that is left. It belongs to the caller now, who must free it.

The theorem says that there is such a run without an interruption in the code of the two functions. It does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops this code is not covered. The number of steps is not told, so nothing is said about how long it takes. Of the calls of `malloc` the theorem tells one thing: a new block at the end comes from a call that asked for exactly its size. It does not tell how often or with which other arguments `malloc` is called.

**What is assumed about malloc.** It comes back and answers NULL, or it gives the address of a block that nobody else uses, of at least the size asked for, at a multiple of 16. It may make system calls. What stands in the new block is unknown until the two functions have filled it. Three more things are assumed, and the first one matters most:
- **The new memory is there at once.** Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case, not the exception.
- The heap is in order when `node_new` is called. If the program has written past the end of a block before, or has freed one twice, the theorem says nothing.
- What was in memory before the call of `malloc` can still be read and used after it, and only the C library's own memory has changed.

x19 to x29, the stack pointer and the lower halves of v8 to v15 come back from `malloc` as before. In memory it changes at most the 4608 bytes below the stack pointer of its call and the C library's own memory. I chose the number 4608; a smaller one assumes more. Nobody has shown that a real `malloc` keeps all this.

**What the caller must supply.** The stack pointer is a multiple of 16, and the 4656 bytes below it are free to use: 32 for `node_new`, 16 for `fresh` and 4608 for `malloc`. They are ordinary memory, present, and the program can write and read them. The program can read them at one address only, apart from tagged forms of that address. They are not part of the code and hold no page-table entry. The memory of the C library lies outside them. The code of both functions is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code. No value of x0 is excluded.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 that could be read at the start, outside the 4656 bytes below the stack pointer and outside the C library's own memory. New blocks come out of that memory of the C library. Nothing is said about `errno`, x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**Which code.** The 11 instructions of `node_new` at 0x10000890 and the 7 of `fresh` at 0x10000870 in node_new.elf, sha256 df5907db85c181caecf795424e3aedbd3bcac5bd1f5dd321099d1bd0b661856a. The program is linked for fixed addresses and built as [node_new.c](../node_new.c) says, with the `malloc` of glibc 2.39 at 0x10006ab0. I read the file outside Lean. Lean compared the words with those in the theorem, and the address of `malloc` and its one call with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With value = 5 and the stack below 0x3000 all conditions on the caller hold together. This is a state of the library's model, not a measurement on a computer. A second theorem, `Example.gives_malloc`, shows for the same start that the run really comes to the call of `malloc` in `fresh`, and that a new block of 16 bytes fits at 0x1100 in the allocator's memory there. Without it the result could be about an allocator that always answers NULL.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.node_new.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `VERDICT: conditional`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
