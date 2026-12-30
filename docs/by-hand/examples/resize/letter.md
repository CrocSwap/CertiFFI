**CONDITIONAL on three functions that nobody has looked at: `alloc`, `renew` and `release`, whose addresses stand in the struct at x1.** `resize` calls them to get, move and give back memory. The theorem assumes that they do what is said below, and that all three belong to **one allocator**. If a program puts functions there that do something else, the theorem says nothing about the call. `renew` is the function that makes a block larger or smaller. `resize` passes it the old block and the new size, **not the old size**: it has no argument for that.

You asked: "Prove that resize gives the text room for n bytes and keeps as much of the old text as fits, or changes nothing if there is no memory."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. Nobody else has compared the Lean text with your request. Please do.

**Proved in Lean.** If the assumptions hold, there is a run from the first instruction to the return address, and at its end one of two things is true.
- The lower 32 bits of x0 are 1. The struct at x0 holds the address of the new block and n. The new block begins with the bytes of the old text, as many as fit into n. **Nothing is known about the bytes behind them.** The old block, if there was one, is gone: nobody may use it any more, unless the new one stands at the same address. For n = 0 the struct holds NULL and 0, and there is no new block.
- The lower 32 bits of x0 are 0. The struct is unchanged, and the old block is still there with the same bytes. This comes only if the allocator answered NULL.

The statement also says which of the three functions is called, once at most, and with which arguments: `release` for n = 0, `alloc` if there is no text yet, `renew` if there is one. For `alloc` and `renew` it names all arguments, for `release` only the block: that `release` also gets the address of the struct with the three pointers is not part of the theorem. It does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code of `resize` is not covered. Nothing is said about the number of steps.

**Not covered.** A struct with an address but size 0, or with NULL and a size other than 0. A struct in which one of the three pointers is NULL, or leads into the code of `resize` itself. A call in which the holder's struct shares a byte with the text, the allocator's struct or the 96 bytes below the stack pointer. For these the theorem says nothing, not even that the function returns.

**What is assumed about the three functions.** Each comes back. They may make system calls.
- `alloc(pool, n)` answers NULL, or it gives a block of at least n bytes that nobody else uses.
- `renew(pool, old, n)` answers NULL, and then the old block is still there, unchanged. Or it gives a block of at least n bytes that begins with the old bytes, as many as the old block has, but no more than n, and then the old block is gone. The new one may stand at the old address.
- A new block ends at or below address 2^55. An allocator that puts a tag into the top byte of its addresses is not covered.
- `release(pool, block)` takes the block back, whatever stands in its first argument.
- After the call of `renew` everything can still be used that did not belong to the library before it, but for the blocks that it took. The library is here the allocator with its own memory. For the other two the same is assumed: what was in memory before can still be used, but for the block given to `release`.
- **They change nothing that the statement names**, above all not the struct with the three pointers. Many allocators keep their place there; for those the theorem says nothing.
- **New memory is there at once.** Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case.
- The heap is in order when `resize` is called: nobody has written past the end of a block or given one back twice.
- At most 64 bytes below the stack pointer of the call change. I chose the number 64; a small one assumes more, and a real allocator can need far more.
- x19 to x29, the stack pointer and the lower halves of v8 to v15 come back as before.

**What the caller must supply.** x0 is the address of the struct with the text and its size, x1 that of the struct with the three pointers, x2 is n, all 64 bits. If there is a text, its block came from this allocator, has at least the size in the struct, and nobody has given it back yet. The stack pointer is a multiple of 16, and the 96 bytes below it are free to use: 32 for `resize` and 64 for the functions that it calls. The code is in memory exactly as in the file. Linux may move the whole file by any multiple of 4096 below 2^54. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 that could be read at the start, outside the struct at x0, the 96 bytes, the old block if it is gone, and the allocator's own memory. Nothing is said about `errno`, the upper half of x0, x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**Trusted for the load address, not proved.** Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that the file names for this. The tool has read these places, and none of them is code.

**Which code.** The 30 instructions of `resize` at 0x420 in the file resize.elf, sha256 6c0c969678819dc5fc353eb606570de21944286e7df95cdf076579519d39591f, built as [resize.c](../resize.c) says. I read the file outside Lean. Lean compared the words with those in the theorem, and the places of the three calls. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text, and nothing of `my_alloc`, `my_renew` and `my_release` in the same file: they are there so that the program can run, and no theorem speaks of them.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Examples.** `Example.runs` shows one call that meets all conditions and in which a block is given back. Two more theorems show that the answers with a new block are possible: `Example.gives_at_0` for `alloc`, and `Example.moves_at_1` for `renew`, with a text of 16 bytes that becomes one of a single byte. Without them the result could be about an allocator that always answers NULL. These are states of the library's model, not measurements on a computer. `Wrong.lean` shows what the rules don't allow: to read the old block after it has moved, to give it back a second time, and to ask for size 0.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.resize.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command, with `--joint`, ended with `VERDICT: conditional`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
