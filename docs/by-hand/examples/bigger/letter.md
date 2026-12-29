You asked: "Prove that bigger returns 1 exactly when a is greater than b."

**I wrote the model.** Nobody else has compared it with what you want. Please do. The claim text is `WorksVector` of the library.

**Proved in Lean.** From the first instruction there is a run of 3 instructions to the return address. After it, w0 is 1 if `a` is greater than `b`, and 0 if not. A second theorem in the same file, `every_run`, says that every run without interruption ends so. The command `check` does not show the second one. A call that an interrupt, a page fault or a signal stops is not covered.

**NaN and zero.** If `a` or `b` is a NaN, the answer is 0. So `bigger(a, b) == 0` does not mean that `a` is at most `b`. +0 and -0 count as equal. That is what C asks for with doubles of IEEE 754.

**One condition on the floating-point settings.** The register FPCR must be 0, as Linux sets it when a program starts. With another FPCR the theorem says nothing. For example, a program linked with `-ffast-math` can start with an FPCR under which very small numbers count as zero. The call may set bits in FPSR, for example if a number is a NaN, and the theorem says nothing about that.

**Vector registers.** `a` arrives in d0 and `b` in d1. The theorem holds only if the program may run floating-point and vector instructions. Ordinary Linux programs may, most kernel code may not. The function changes no vector register, but the statement promises only that d8 to d15 (the lower halves of v8 to v15) are as before. A function that calls this one and keeps something in another vector register over the call is not covered.

**What the caller must supply.** Any two bit patterns in d0 and d1. The function reads no memory for data and uses no stack. The code is in memory at its address with exactly the bytes named below, and nothing changes it during the call. The return address is in x30, is below 2^55 and lies outside the code.

**Afterwards.** In that run x1 to x30, the stack pointer and all memory that the program can read are as before. The theorem says nothing about the upper half of x0 and about the condition flags.

**How the values are read.** The 64 bits of d0 and d1 as doubles of IEEE 754. The comparison is defined in the library, in FpValueCompare.lean, by whole numbers that count units of 2^-1074. The result is the 32 bits of w0, in C an `int`.

**Which code.** The 3 instructions of `bigger` at 0x10000830 in bigger.elf, sha256 6a33d02a52a0ae1ac6028132ef2e02f56570d9cd98336abedb752b105552c7fc. I read the file outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text. I looked up in the declaration that `bigger` returns an `int`.

**The system.** The theorem does not cover a program in a virtual machine, as on many rented servers. The processor, the system, the program and the call must be as listed in docs/MATRIX.md, "What a pass means and assumes". For example: all pages of the code and the data are already in memory, no interrupt is pending when the function is entered, and no debugger is active. I tested no computer against that list. Nothing is shown about time.

**Example.** `a` = 3.0 and `b` = 2.0, and the answer is 1. An instruction before the first one, `ldp d0, d1, [x0]`, loads the two numbers in the library's model. It belongs to the example and is not in the program file. This is a state of the model, not a measurement on a computer. It meets all conditions of the theorem, so they can hold together.

This is a Lean theorem, not a pass of the CertiFFI tool: `OpenDoor.bigger.result` and `OpenDoor.bigger.every_run`, with the axioms propext, Classical.choice and Quot.sound. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here.
