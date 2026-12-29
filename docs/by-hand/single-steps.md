# One proved step for each instruction

For a proof by hand that goes through a function instruction by instruction. Read [the chapter on proofs by hand](README.md) first; this page is about one part of it.

You don't have to prove what an instruction does. The library has a proved step for 124 kinds of instruction, a command writes the steps of your function, and lemmas turn the result into plain words. This page shows it once, from three instructions to the finished function, also when Linux interrupts it. The files are in [steps](steps).

## 1. Get the steps

```
gcc -O2 -static -no-pie -mbranch-protection=none -o steps.elf docs/by-hand/steps/steps.c
python3 -B -m tools.open_door.paths --elf steps.elf --function five --cut 1 --cut 2 --out work
```

Give a cut at every instruction except the first; 0 is always a cut. You get `work/OpenDoor/five/Paths.lean` with a theorem `pathK.body` for each instruction, two for a branch. Each says: from the state `t` (registers `t.g`, stack pointer, flags, memory `t.V`) the processor comes to the next instruction in the state `pathK.out`. The theorem for a `ret` makes no step; the `ret` itself comes in section 3.

For a load or store you show two things:

- `span`: the bytes lie in the memory `P` that the function may touch, below 2^55, and the address is aligned as the theorem says.
- `perm`: the bytes are ordinary memory and can be read, with this value, or written.

If the base register is the stack pointer, the stack pointer itself must be a multiple of 16. The list of accesses is kept.

A function of 3 instructions took Lean about 10 s on a GB10. Fewer cuts give fewer, longer steps, and that is faster. Take single steps where you want to look closely.

**If you write a step yourself,** because `paths` does not write it: a theorem `step…Timed` of the library says where the processor goes, but nothing about the list of accesses, which is called `Recorded`. Two theorems add it:

- `ByteAccess.recordAt` for a load or store whose address is a base register plus a constant, or plus another 64-bit register without a shift. It takes the step, `span` and `perm`, and gives a `RecordedContractN` of one step, as `body` does.
- `Recorded.noData` for an instruction that touches no data and is no branch. It gives `Recorded` for this step.

`.seq` joins two steps of the first kind, `.append` two of the second. `CertiFFI/Card/Entry/CallSafety/LibraryOwn.lean` uses both. The listing exists twice, as `OpenDoor.NAME.listing` and, in `Paths.lean`, as `OpenDoor.NAME.Steps.NAME.listing`. Both hold the same instructions, but for Lean they are two definitions. If a fact about one doesn't fit the other, prove first that the two agree in what you need, with `decide +kernel`.

## 2. Say in plain words what a step does

`pathK.out` is exact, but hard to read. One lemma each makes it plain. `t.g[1]` is x1 before the step.

| instruction | after the step | with |
|---|---|---|
| `ldr x0, [x0, #8]` | x0 = the 8 bytes at x0 + 8 | `Transfer.loadX` |
| `mov x2, x0` (an `orr`) | x2 = x0 | `Transfer.copyX` |
| `mov x2, #7` (`movz`) | x2 = 7 | `decide +kernel` |
| `add x1, x1, #5` | x1 = x1 + 5 | `Transfer.addImm` |
| `add x0, x1, x0` | x0 = x1 + x0 | `Scalar.addLslX` |
| `str x1, [x2, #8]` | the 8 bytes at x2 + 8 are x1; all other bytes and the registers as before | `rfl` |
| `cmp x0, x1` | the flags of x0 - x1; registers as before | `WordResult.read64` |
| `csel x0, x1, x2, lo` after `cmp a, b` | x0 = x1 if a < b (unsigned), else x2 | `CompareValue.cselX` with `sub_lo` |

The full proofs are in [Plain.lean](steps/Plain.lean) and [Kinds.lean](steps/Kinds.lean).

## 3. Join the steps and finish

```
ldr x0, [x0, #8]        u64 five(struct box *s, u64 k) { return s->b + k; }
add x0, x1, x0
ret
```

- **Join:** `one.seq two` makes two steps into one and keeps the list of accesses (`Plain.both`).
- **Finish:** `Finish.atRet` adds the `ret`. The result is a `Claim.Returns`: there is a run of 3 instructions to the return, after it x0 = k + s->b, and the other registers, the stack pointer and the memory are as before. It touches nothing outside `P` (`Whole.returns` in [Whole.lean](steps/Whole.lean)).

"The memory" means here: every byte at an address below 2^55. A loop needs an induction on top of the steps, see section 9 of the chapter on proofs by hand.

## 4. When Linux interrupts the call

This is a second theorem; the first says nothing about interrupted calls. It takes one line more, `Returns.interruptible` (`Whole.interrupted`). Nothing is proved again for the instructions; Lean's kernel computes `retryable` on their list. So don't copy your proof for this.

> If Linux interrupts the call, however often, and the call returns, then it returns the same result: x0 is k + s->b, and the declared memory is as in the run without interruption. We assume that Linux gives back registers, memory and settings after every interruption. Signals are not covered. The theorem does not say that the call returns. We have not shown for this example that all conditions can hold together.

## 5. What was tried

The files here pass, with the axioms propext, Classical.choice and Quot.sound or fewer. Then we made one wrong change at a time, nine in all: another sign, another number, another register, another address, `≤` for `<`, one instruction too few. Lean refused each at its own place. A refused proof shows only that this proof fails.

The three functions are small and written for this page. They don't measure what can be proved. The theorems are plain theorems, not a pass of the tool, and `check` has not seen them.

## 6. What is missing

1. **Calls.** `bl` is one of the five most frequent kinds. With a cut at the call, as in section 1 (not possible at instruction 0), `paths` writes the steps before and after it. The step of the call is not in the file; you prove it from the claim of the called function. This page does not show that. Without the cut, `paths` leaves out every way that comes to the call and says so in its first lines. If no way is left, it stops. You can also name the called functions with `--callee`: each one that is reached, also through other callees. `paths` then refuses recursion, a branch with a condition into another function, and a call to an address that has no name in the ELF file. A plain jump into another function at the end is accepted like a call, but no way starts behind it. What the tool itself accepts is in [Several functions and calls between them](../MATRIX.md#several-functions-and-calls-between-them). `paths` writes no step for `blr` and `br`.
2. **`paciasp`, `autiasp` and `bti`.** `paths` writes their steps, but only for a proof by hand of runs without interruption, so section 4 does not apply to a function with them. The tool gives no pass for such a function. Read [Branch protection](../MATRIX.md#branch-protection) first: it names the conditions that you must put into your letter. All 12 Ubuntu libraries of section 8 are built with these instructions.
3. **Vector and floating-point instructions.** Most vector instructions on whole numbers have a step. Calculations with floating-point numbers and most conversions have none. [vector-registers.md](vector-registers.md) names all that have one; the table below leaves them out.
4. **Some operands of loads and stores** get no step from `paths`. Examples are `ldr x2, [x0, xzr]`, `ldrb wzr, [x0, x1]`, and `ldr xzr, [x0, #8]`. `listing` looks at each instruction alone and names those whose step `paths` does not write. The library may still have a theorem for them.
5. **The single reads.** The steps keep the list, but no lemma here says in one line "it reads exactly these 8 bytes".
6. **Plain words for the rest.** Where the last column of the table is empty, we have not looked for a lemma, or there is none.

## 7. Which theorem for which instruction

Counted by single instructions, `paths` can write all steps, except those of the calls, for at most 4,514 of the 5,883 exported functions of 12 libraries that we chose. Each of the 5,883 contains `paciasp`, so the limits of section 6, point 2, hold for all of them. 2,233 of the 4,514 call another function with `bl`, and the step of the call is yours (see section 6). It must also show that the call leaves the signing key unchanged. `SignedCall.callWorksKeepKey` and `SignedCall.callWorksSignedKeepKey` prove that, and `check --callee` accepts such proofs. Some of the 4,514 may end in a plain branch to another function. We did not count them, and `paths` writes no step for that branch. This is an upper limit and no count of provable functions: `listing` was asked about each instruction alone, not about the whole function. `paths` reads programs with fixed addresses, and of a shared library only some functions, see [any-address.md](any-address.md). For the others you need a program with fixed addresses that contains the function. The libraries are listed in section 8, the script is [count.py](steps/count.py), its output [counts.txt](steps/counts.txt).

The percentages in the table are shares of the 451,807 instructions of these functions. They say which kinds to learn first, and nothing about other software. A theorem in the table does not mean that `paths` writes the step for every operand, see point 4 of section 6.

[table.py](steps/table.py) makes the table from the tool's own list and stops if a name is not in the library. The last column is chosen by hand: **tried** means used in section 2 or 3, the others are named by reading only. The step theorems are in `CertiFFI/Card/Walk`, the lemmas in `CertiFFI/Card/Entry/CallSafety`.

| kind | % | step theorem | plain words |
|---|---|---|---|
| ldrU | 13.15 | stepLdrU, stepLdrUNormalTimed | **tried** Transfer.loadX, loadW |
| orr | 9.89 | stepOrr | **tried** Transfer.copyX (mov), Scalar.orX, zeroOrr |
| movz | 7.09 | stepMovz | **tried** as in Kinds.lean; Transfer.zeroX (0 only) |
| addImm | 6.26 | stepAddGpr, stepAddSp | **tried** Transfer.addImm, addSP |
| bl | 5.44 | stepBl, stepBlCall |  |
| strU | 5.33 | stepStrU | **tried** none needed (rfl) |
| condBranch | 4.57 | stepBcond |  |
| adrp | 4.50 | stepAdrp |  |
| jump | 4.30 | stepJump |  |
| cbz | 3.89 | stepCbz | CompareValue.cbzX, cbzW |
| subsImm | 3.15 | stepSubsImm | FlagValue.arithmetic, then CompareValue.sub_lo, sub_eq, ... |
| ldp | 3.05 | stepLdpW, stepLdpX |  |
| stp | 2.44 | stepStpW, stepStpX, stepStpWHalf, stepStpXHalf |  |
| autiasp | 1.94 | stepAutiasp |  |
| subsShift | 1.86 | stepSubsShift | **tried** FlagValue.arithmetic, then CompareValue.sub_lo, sub_eq, ... |
| ldpPost | 1.68 | stepLdpPost, stepLdpPostFlags |  |
| ret | 1.64 | stepRet |  |
| cbnz | 1.51 | stepCbnz | CompareValue.cbnzX, cbnzW |
| paciasp | 1.30 | stepPaciasp |  |
| ldrbU | 1.12 | stepLdrbU |  |
| stpPre | 1.10 | stepStpPre |  |
| addShift | 0.96 | stepAddShift | **tried** Scalar.addLslX |
| csinc | 0.86 | stepCsinc | FlagValue.select_eq with CompareValue.csincX, csincW, cset |
| ccmpImm | 0.83 | stepCcmpImm | CompareValue.compare_eq, both, either |
| subImm | 0.75 | stepSubGpr, stepSubSp |  |
| movn | 0.70 | stepMovn |  |
| bti | 0.60 | stepBti |  |
| andImm | 0.58 | stepAndImm |  |
| andShift | 0.52 | stepAndReg | Scalar.andX |
| subShift | 0.43 | stepSubShift | Scalar.subRegX, subLslX |
| tbnz | 0.42 | stepTbnz |  |
| ubfm | 0.41 | stepUbfm |  |
| sbfm | 0.40 | stepSbfm |  |
| strbU | 0.35 | stepStrbU |  |
| addsImm | 0.34 | stepAddsImm |  |
| tbz | 0.34 | stepTbz |  |
| movk | 0.33 | stepMovk |  |
| csel | 0.32 | stepCsel | **tried** FlagValue.select_eq with CompareValue.cselX, cselW |
| nop | 0.30 | stepNop |  |
| ldrhU | 0.27 | stepLdrhUTimed |  |
| ldrReg | 0.25 | stepLdrRegTimed, stepIndexedLoad |  |
| ldrbReg | 0.24 | stepLdrbReg, stepLdrbRegExt, stepIndexedLoad |  |
| orrImm | 0.24 | stepOrrImm |  |
| strhU | 0.19 | stepStrhUTimed |  |
| addExtend | 0.17 | stepAddExtend, stepAddExtendGpr, stepAddExtendSp |  |
| ldur | 0.17 | stepLdur |  |
| ccmpReg | 0.16 | stepCcmpReg | CompareValue.compare_eq, both, either |
| andsShift | 0.15 | stepAndsShift |  |
| ldrshU | 0.15 | stepOffsetLoad |  |
| andsImm | 0.11 | stepAndsImmTimed |  |
| ldrbPre | 0.11 | stepLdrbPreTimed |  |
| strReg | 0.10 | stepStrReg |  |
| smaddl | 0.09 | stepSmaddl |  |
| strbReg | 0.09 | stepStrbReg, stepStrbRegExt |  |
| stur | 0.07 | stepStur |  |
| eorShift | 0.06 | stepEorReg | Scalar.xorX |
| ldrbPost | 0.06 | stepLdrbPost |  |
| ldrswU | 0.06 | stepOffsetLoad |  |
| lslv | 0.05 | stepLslvTimed |  |
| lsrv | 0.05 | stepLsrv |  |
| bfm | 0.04 | stepBfm |  |
| ldrhReg | 0.04 | stepIndexedLoad |  |
| ldrPost | 0.03 | stepLdrPost, stepLdrPostNormal |  |
| ldurb | 0.03 | stepOffsetLoad |  |
| madd | 0.03 | stepMadd | Scalar.maddX, mulX |
| strbPost | 0.03 | stepStrbPost |  |
| umaddl | 0.03 | stepUmaddl |  |
| bic | 0.02 | stepBic | Scalar.bicX |
| ccmnImm | 0.02 | stepCcmnImm |  |
| csinv | 0.02 | stepCsinv | FlagValue.select_eq with CompareValue.csinvX, csinvW, csetm |
| eorImm | 0.02 | stepEorImm |  |
| orn | 0.02 | stepOrn |  |
| rev16 | 0.02 | stepRev16Timed |  |
| strPost | 0.02 | stepStrPost |  |
| sturb | 0.02 | stepSturb |  |
| udiv | 0.02 | stepUdiv |  |
| addsShift | 0.01 | stepAddsShift |  |
| adr | 0.01 | stepAdr |  |
| asrv | 0.01 | stepAsrvTimed |  |
| csneg | 0.01 | stepCsneg | FlagValue.select_eq with CompareValue.csnegX, csnegW |
| extr | 0.01 | stepExtr |  |
| ldrPre | 0.01 | stepLdrPreTimed |  |
| ldrsbU | 0.01 | stepOffsetLoad |  |
| ldrshReg | 0.01 | stepIndexedLoad |  |
| ldurh | 0.01 | stepOffsetLoad |  |
| msub | 0.01 | stepMsub |  |
| rev | 0.01 | stepRev |  |
| sdiv | 0.01 | stepSdiv |  |
| strhReg | 0.01 | stepStrhReg |  |
| sturh | 0.01 | stepSturh |  |
| subExtend | 0.01 | stepSubExtendGpr, stepSubExtendSp |  |
| subsExtend | 0.01 | stepSubsExtend |  |
| umulh | 0.01 | stepUmulh |  |
| adc | 0 | stepAdc |  |
| adcs | 0 | stepAdcs |  |
| addsExtend | 0.00 | stepAddsExtend |  |
| bicsShift | 0.00 | stepBicsShift |  |
| clz | 0.00 | stepClzTimed |  |
| eonShift | 0 | stepEonReg |  |
| ldpPre | 0.00 | stepLdpPreTimed |  |
| ldrhPost | 0.00 | stepLdrhPost |  |
| ldrhPre | 0 | stepLdrhPreTimed |  |
| ldrsbPost | 0.00 | stepLdrsbPost |  |
| ldrsbReg | 0.00 | stepIndexedLoad |  |
| ldrshPost | 0.00 | stepLdrshPost |  |
| ldrswPost | 0.00 | stepLdrswPost |  |
| ldrswReg | 0.00 | stepIndexedLoad |  |
| ldursb | 0 | stepOffsetLoad |  |
| ldursh | 0 | stepOffsetLoad |  |
| ldursw | 0.00 | stepOffsetLoad |  |
| mrs (DIT only) | 0 | stepMrsDitSys |  |
| msr (DIT only) | 0 | stepMsrDitSys |  |
| msrImm (DIT and SSBS only) | 0 | stepMsrImmDitSys, stepMsrImmSsbsSys |  |
| rbit | 0 | stepRbitTimed |  |
| rorv | 0 | stepRorvTimed |  |
| sb | 0 | stepSbSys |  |
| sbc | 0 | stepSbc |  |
| sbcs | 0 | stepSbcs |  |
| smulh | 0.00 | stepSmulh |  |
| stpPost | 0 | stepStpPost |  |
| strPre | 0.00 | stepStrPreTimed |  |
| strbPre | 0.00 | stepStrbPreTimed |  |
| strhPost | 0.00 | stepStrhPostTimed |  |
| strhPre | 0 | stepStrhPreTimed |  |

## 8. The 12 libraries

As Ubuntu 24.04.5 ships them for Arm.

| file | package | version | sha256 (start) |
|---|---|---|---|
| libz.so.1 | zlib1g | 1:1.3.dfsg-3.1ubuntu2.2 | e3bc90ee8cce4677 |
| libsqlite3.so.0 | libsqlite3-0 | 3.45.1-1ubuntu2.8 | ffab9364e26ea7be |
| libexpat.so.1 | libexpat1 | 2.6.1-2ubuntu0.6 | b4b445a092ad711e |
| libxml2.so.2 | libxml2 | 2.9.14+dfsg-1.3ubuntu3.10 | 7740d5c135a38eb4 |
| libzstd.so.1 | libzstd1 | 1.5.5+dfsg2-2build1.1 | fe726238b170b83a |
| libssl.so.3 | libssl3t64 | 3.0.13-0ubuntu3.16 | cd89f6e6eea72583 |
| libcurl.so.4 | libcurl4t64 | 8.5.0-2ubuntu10.16 | de8d6331f6afe49c |
| libpng16.so.16 | libpng16-16t64 | 1.6.43-5ubuntu0.7 | cb6e50ae78b927c6 |
| libpcre2-8.so.0 | libpcre2-8-0 | 10.42-4ubuntu2.1 | aa4e91ff910dbb8e |
| libncursesw.so.6 | libncursesw6 | 6.4+20240113-1ubuntu2.2 | 6f9ae096fba985cd |
| libarchive.so.13 | libarchive13t64 | 3.7.2-2ubuntu0.9 | cec432ab47375e80 |
| libevent-2.1.so.7 | libevent-2.1-7t64 | 2.1.12-stable-9ubuntu2.2 | 930690b0f2a219cc |

## 9. Rare instructions that stand alone

Some instructions have a step, but no way goes through them, and they are not in the table above. A way ends before such an instruction, and the next one starts behind it. `paths` writes the theorem `singleN.step` for instruction N, from any state `t`, as `pathK.body` does. It joins with the ways before and behind it in the same manner. They use ordinary registers only, so a function with them keeps the claims that it can have without them.

| instructions | what the step says |
|---|---|
| LDAR, LDARB, LDARH, LDAPR (X or W), STLR, STLRB, STLRH | the load or store itself, at a multiple of its size, for the one thread of the theorem |
| DMB, ISB | the state stays as it is |
| PRFM with a constant or a register as offset | the state stays as it is, and nothing is read |
| LDPSW, also with a move of the pointer before or after | two signed numbers of 32 bits, at a multiple of 4 |
| LDRSB, LDRSH, LDRSW with a move of the pointer before | one signed number |
| UMSUBL | a number of 64 bits minus the product of two numbers of 32 bits |

No name yet, among others: exclusive loads and stores (LDXR, STXR), atomic instructions (LDADD, CAS, SWP), DSB, and those of the table that move the stack pointer.

**Other threads.** `check` prints this line for a function with one of LDAR, LDARB, LDARH, LDAPR, STLR, STLRB, STLRH, DMB or ISB, also if only a function given with `--callee` has it. Put it into your answer:

> This function has instructions that order its memory accesses for other threads. The theorem holds only if no other thread changes this memory during the call. It says nothing about the order that another thread sees.

People use these instructions because of the other threads, so say clearly that this part is not proved. [publish](examples/publish) is a finished example: it stores a number and then, with STLR, a 1 that says that the number is there. Its theorem says what the memory holds at the end. It does not say that another thread that sees the 1 also sees the number.

**Prefetches.** For PRFM `check` prints this line:

> This function has a prefetch. Its address may lie outside the memory named here. The theorem counts it as no access: nothing is said about caches or time.

A function with one of the instructions of this section can't be given with `--assumed` yet. Prove it, and give it with `--callee`. The command `memory` doesn't know them either.
