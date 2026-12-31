You asked: "Prove that table_get(t, key, none) finds the value for a key in our hash table, for a table of any size, and returns `none` if the key isn't there."

I wrote the statement myself, with the claim `ShapeCertified` of the library. Nobody else has compared the Lean text with your words. Please do.

**Proved in Lean.** Take the chain that begins in slot `key % count` of the table. If an entry of this chain has this key, `table_get` returns the value of the first such entry. If none has it, or the slot is empty, it returns `none`. This holds for every number of slots from 1 up and every number of entries. Two entries may have the same key, and two slots may lead into the same chain.

From the first instruction there is a run to the return address with this result. It has 10 instructions if the slot is empty, 9 + 5k if none of the k entries of the chain matches, and 13 + 5k if the entry behind k others matches. That is a number of instructions, not a time. The theorem does not say that every run goes this way. A call in which an interrupt, a page fault or a signal stops the code is not covered.

**What the statement does not say.** It speaks about the chain of this one slot, as the function does. If your program put an entry into a wrong slot, `table_get` doesn't find it and returns `none`, and the theorem says just that.

**Which calls are left out.**
- `t` is NULL.
- `count` is 0.
- The entries can't be numbered so that each `next` leads to an entry with a higher number. So no chain may run in a circle, also not one that the function never follows.
- A damaged table: a link that leads somewhere else, or a `count` larger than the array.

A call in which the table and an entry begin at the same address may be left out, too. In a table that your program built, this doesn't happen.

**What the caller must supply.** The table is 8 bytes for `count`, then `count` pointers of 8 bytes. An entry is 24 bytes: `next`, `key`, `value`. Each begins at a multiple of 8 and ends at or below 2^55, and all its bytes are ordinary memory that is present and that the program can read. This holds for all entries, also for those that the function doesn't look at. I took these places from the C text and did not compare them in Lean. Lean does not know whether an entry was freed. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes the table, the entries or the code. If another thread or process writes them before the call, they must be handed over properly, for example with a lock. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x5 to x30, the stack pointer, the lower 128 bits of V0 to V31 and every byte that the program can read at an address below 2^55 are as before. The function touches no other data. The theorem says nothing about x1 to x4, the condition flags and the upper bits of the SVE registers.

**How the values are read.** `key`, `value` and `none` are compared and returned with all 64 bits, without a sign.

**Which code.** The 16 instructions of `table_get` at 0x10000830 in the file tails.elf, sha256 dce1b13896e946601561dc64c7900fe9a02c5cffe02bb7415faf11b5bdbf52bd, built as [tails.c](../tails.c) says. I read the file outside Lean. Lean compared the words with those in the theorem. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". I tested no computer against that list.

**Example.** A table with two slots at 0x100000000: slot 0 is empty, slot 1 leads to an entry with key 5 and value 50, and that one to an entry with key 9 and value 90. With `key` = 9 and `none` = 77 all conditions hold together. The result is 90. This is a state of the library's model, not a measurement on a computer.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.table_get.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
