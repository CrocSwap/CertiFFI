**CONDITIONAL on realloc.** `more` calls `realloc` of the C library, at 0x10006d84. Nobody has proved what its code does. The theorem assumes it. If the assumption is false for the call that `more` makes, the theorem says nothing about that call of `more`.

You asked: "Prove that more gives me a block with room for eight numbers that begins with my two, or NULL, and that I lose nothing if there is no memory."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** From the first instruction there is a run to the return address, and it ends in one of two ways:
- x0 is NULL. Then your block is still yours, at the same address, with the same two numbers.
- x0 is the address of a new block of 64 bytes, a multiple of 16. Its first 16 bytes are your two numbers. Nothing is said about the 48 bytes behind them: they are not zeros. Your old block is gone. Whoever still has a pointer to it must not use it.

The new block may stand at the old address. The theorem doesn't say when which answer comes: NULL may come although there is memory. It says that there is such a run without an interruption in the code of `more`. It does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops this code is not covered. The number of steps is not told, so nothing is said about how long it takes. The theorem does not tell whether, how often or with which arguments `realloc` is called.

**Test the answer.** `p = more(p);` loses your block if the answer is NULL and nobody else has kept its address: then nobody can give it back. Write `q = more(p);` and look at `q` first, as `main` in [more.c](../more.c) does.

**Proved for each call of realloc.** The size is not 0, and x0 is a block that is given out at that moment. This holds for every such call that the function makes; how many there are the theorem does not tell.

**What is assumed about realloc.** It gets the old block in x0 and the new number of bytes in x1. It comes back to the instruction behind the call, with one of the two answers above. It may make system calls; what Linux does then is not proved. More is assumed:
- The heap is in order when `more` is called. If the program has written past the end of a block before, or has freed one twice, the theorem says nothing.
- The new memory is there at once. Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case. The same goes for a block that stays where it is and only grows.
- A new block ends at or below address 2^55. An allocator that puts a tag into the top byte of its addresses is not covered.
- All memory that could be read before the call is unchanged after it, except the old block if it is gone, the C library's own memory, such as `errno`, and at most the 4608 bytes below the stack pointer of the call. I chose the number 4608; a smaller one assumes more.
- Memory that could be used before can still be used, except the old block if it is gone. x19 to x29, the stack pointer and the lower halves of v8 to v15 come back as before.

One AI agent, not the one who wrote the description, has compared it with the machine code of glibc 2.39 of Ubuntu. For another library or version somebody has to look again.

**What the caller must supply.** x0 is not NULL. It points to the start of a block of at least 16 bytes that came from the allocator to which this `realloc` belongs, and that nobody has given back yet. x0 is a multiple of 8, and the 16 bytes are present and can be read. The block ends, with all its bytes, at or below 2^55. The stack pointer is a multiple of 16, and the 4624 bytes below it are free to use: 16 for `more` and 4608 for `realloc`. They lie outside the block and outside the C library's memory. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. No other thread uses the allocator during the call: none asks it for memory, and none gives memory back. A call during which a signal handler of the program runs and changes memory, `errno` too, is not covered. The return address is in x30, is below 2^55 and lies outside the code. For x0 = NULL the theorem says nothing.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 that could be read at the start, outside the old block if it is gone, outside the 4624 bytes below the stack pointer and outside the C library's own memory. If another thread changes other memory meanwhile, "as before" means only that this function did not change it. Nothing is said about `errno`, also if the call succeeds, about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15. Your numbers can stay in registers, on the old stack or in the freed memory: the function erases nothing.

**How the values are read.** The block has two numbers of 8 bytes, at 0 and at 8, lowest byte first.

**Which code.** The 6 instructions of `more` at 0x10000830 in more.elf, sha256 4ccbb9a90a5400e0f1a37d31a042d26e1f7dbd9a774b4e2d1194ffc166b0186f. The program is linked for fixed addresses and built as [more.c](../more.c) says. The C library is linked into it, so with another version of the library the file and its addresses are others. I read the file outside Lean. Lean compared the words with those in the theorem, and the address of `realloc` and its one call, at 0x1000083c, with the assumption. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Examples.** `Example.runs` shows one call that meets all conditions, with the block at 2^32. `Example.moves_realloc` shows that in this call `more` comes to `realloc` with this block, and that a new block of 64 bytes fits. Without it the result could be about a `realloc` that always answers NULL. These are states of the library's model, not measurements on a computer. `Wrong.lean` shows what the rules don't allow, whatever the program looks like: to use the old block after it has moved or to give it back once more, to write through NULL, to ask for size 0, and to say more of the new block than anybody knows.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.more.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `VERDICT: conditional`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
