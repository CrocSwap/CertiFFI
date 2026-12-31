You asked: "Prove that pick returns entry x & 15 of the table."

**I wrote the model and the description of the memory.** Nobody else has compared them with what you want. Please do. The claim text is `CertifiedWith` of the library, with the table as a constant of the program file. The command `memory` wrote it from the description, and `check` has compared the two.

**Proved in Lean.** If the 64 bytes named below stand at 0x10000270 and can be read when the function starts, there is a run to the return address, and the lower 32 bits of x0 are entry x & 15 of the table. x is the lower 32 bits of x0 at the start; only its lowest 4 bits matter, so no input is excluded. The theorem names no number of instructions. It says that there is such a run without interruption. It does not say that every run goes this way. A call that an interrupt, a page fault or a signal stops is not covered.

**The table.** 16 entries of 4 bytes at 0x10000270, 64 bytes in all. The number comes from the size of `tab` in `readelf -sW`. The entries are 3, -1, 4, 1, -5, 9, 2, 6, 5, 3, -5, 8, 9, -7, 9, 3, read as signed numbers of 32 bits, lowest byte first. **The check command read these bytes from the program file and compared them with the statement (`--constant tab`).** Linux maps them so that the program can't write to them. Nobody has checked that they still stand there when the function is called: the program itself, its start code or a debugger can change that.

**What the caller must supply.** The table is present, ordinary memory and readable. The code is in memory at its address with exactly the bytes named below. During the call no other thread, process, signal handler or device changes the code or the table. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x18 to x30, the stack pointer and every byte that the program can read are as before. The function touches no data outside the table. The code overwrites x1. The theorem says nothing about x1 to x17, the upper 32 bits of x0, the condition flags and the upper bits of the SVE registers.

**Which code.** The 5 instructions of `pick` in nums.elf, at the address that this file gives for it, sha256 2778cf8a713b33cc337e0efc911356af4687b6219f961ed0bfb7414fd41f91bd. All addresses hold for this file only: after a new link they can change. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the table are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** With x0 = 5 the function returns entry 5, which is 9. This is a state of the library's model, not a measurement on a computer. It shows that the conditions can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.pick.result`, with the axioms propext, Classical.choice and Quot.sound. The handbook's check command ended with `CHECKED, NOT A PASS`. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass would also cover every run without interruption. This theorem speaks of one.
