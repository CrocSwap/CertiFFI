**CONDITIONAL on strlen.** `text_size` calls strlen at 0x10000100. Nobody has proved what the code at that address does. The theorem assumes it. If the assumption is false for the call that `text_size` makes, the theorem says nothing about that call of `text_size`.

You asked: "Prove that text_size returns the number of bytes that a text needs, its zero byte included, and 0 for NULL."

I wrote the statement myself, with the joint claim of the library, `CertifiedJoint`. You agreed to it in plain words before I proved it. Nobody else has compared the Lean text with them. Please do.

**What is assumed about strlen.** The call that `text_size` really makes comes back to the instruction behind the call, without a system call and without an interrupt on the way. Afterwards x0 holds the number of bytes in front of the first zero byte. x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables are as before. No other byte has changed, except in the 512 bytes below the stack pointer of the call and in the memory that belongs to the C library itself, `errno` for example. That 512 bytes are enough is part of the assumption. I chose the number; a smaller one assumes more.

**Proved in Lean.** From the first instruction there is a run to the return address. If the pointer is not NULL, x0 then holds the number of bytes of the text with its zero byte: 5 for "abcd", 1 for the empty text. If the pointer is NULL, x0 holds 0, and strlen is not called. The theorem says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered. The number of steps is not told, so nothing is said about how long it takes.

**What the caller must supply.** x0 is NULL, or it points to a text that ends with a zero byte. All bytes of the text up to this zero are present, can be read, and end at or below 2^55. The stack pointer is a multiple of 16, and the 528 bytes below it are free to use: 16 for `text_size` and 512 for strlen. The text lies neither in them nor in the memory of the C library, and that memory lies outside the 528 bytes. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes this memory. The return address is in x30, is below 2^55 and lies outside the code. A text without a zero byte is not covered.

**Afterwards.** x19 to x30 and the stack pointer are as before, and all memory below 2^55 outside the 528 bytes below the stack pointer and outside the C library's own memory. So the text is unchanged. Nothing is said about x1 to x18, the flags, FPCR and FPSR, and the vector registers, except the lower halves of v8 to v15.

**How the values are read.** The result is all 64 bits of x0, unsigned.

**Which code.** The 9 instructions of `text_size` at 0x100000d0 in text_size.elf, sha256 261ad6e05bc626e225406c94007ed5b9dd0fd5698f014c4a5cc222c7c45017dd. The program is linked for fixed addresses. I read the file outside Lean. Lean compared the words with those in the theorem, and the address of strlen and the one call to it, at 0x100000dc, with the assumption. The strlen in this file is a small one of our own that stands in for the C library's; nothing is proved about it either. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, it is entered by a direct call, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With the text "abcd" at 2^32, the function returns 5. This is a state of the library's model, not a measurement on a computer. It shows that the conditions on the caller can hold together. It does not show that the assumption about strlen can hold in that state, or that the strlen of the program meets it.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.text_size.result`, with the axioms propext, Classical.choice and Quot.sound. A new Lean kernel has checked it again. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
