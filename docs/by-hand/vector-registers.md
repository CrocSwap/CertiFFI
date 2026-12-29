# Functions that use vector registers

Compilers often copy a struct through vector registers. gcc 13.3 with -O2 turns `*to = *from` for a struct of 32 bytes into `ldp q0, q1, [x1]`, `stp q0, q1, [x0]`, `ret`. The claim text `Works` can't be proved for such a function: it promises that all vector registers stay as they were. For these functions there is `WorksVector`. `listing` tells you when you need it.

**Which instructions.** `listing` and `paths` know the forms below. An instruction that is not here stops the tool with its word; there is no step for it yet.

- Loads and stores of the registers b, h, s, d and q: LDR and STR at a fixed offset, with a register as offset, or with a move of the address register before or after the access; LDUR and STUR. LDP and STP for s, d and q, at a fixed offset or with such a move.
- Constants: MOVI and MVNI in all their forms, and FMOV with a constant, not for half precision. Compilers use MOVI to clear a struct, for example `movi v0.4s, #0` and then `stp q0, q0, [x0]`.
- Whole numbers: ADD, SUB, NEG, ADDP, ADDV; UMAX, UMIN, SMAX, SMIN, UMAXV, UMINV. SUB, NEG and ADDP also for a single number of 64 bits (`sub d0, d1, d2`), ADD not.
- Products of whole numbers: MUL, MLA, MLS, and with a result of twice the width UMULL, SMULL, UMLAL, SMLAL (also their forms with a 2, for the upper half). Each also with one element as the second factor.
- More with whole numbers: CNT, CLZ, ABS; SMAXV, SMINV, UADDLV, SADDLV over a whole register; UMAXP, UMINP, SMAXP, SMINP, UADDLP of neighbours; USHL and SSHL, which shift by numbers in a register. ABS, USHL and SSHL also for a single number of 64 bits.
- Comparisons of whole numbers: CMEQ, CMGT, CMGE, CMHI, CMHS, CMTST, also for a single number of 64 bits; CMEQ, CMGT, CMGE, CMLT, CMLE with zero.
- Bits: AND, BIC, ORR, ORN, EOR, NOT, BSL, BIT, BIF; ORR and BIC with a constant.
- Shifts by a constant: SHL, USHR, SSHR, USRA, SSRA, USHLL, SSHLL, SHRN; also XTN, UADDL, UADDW, SADDL, SADDW.
- Order of the elements: EXT, ZIP1, ZIP2, UZP1, UZP2, TRN1, TRN2, REV16, REV32, REV64, and TBL with one to four table registers.
- Single elements: DUP, INS, UMOV, SMOV. FMOV between two vector registers, and between a vector register and a general one, for 32 and 64 bits.
- FCMP and FCMPE of two doubles, or of a double with zero. Their step asks for FPCR = 0, so the claim has to say it.
- SCVTF from a vector register to a double, for example `scvtf d0, d0`, which reads a signed whole number of 64 bits. Not from a general register (`scvtf d0, x0`), not UCVTF, not for `float`. Its step also asks for FPCR = 0.

Not among them: every other calculation with floating-point numbers, every other conversion, LD1 to LD4 and ST1 to ST4, and instructions that saturate, such as UQXTN: they also change FPSR.

**How the proof goes.** `paths` writes one theorem for each of these instructions: `vector0.step` for instruction 0. The ways between them are `pathK.body`, as in every other function. A way ends before such an instruction, and the next one starts behind it. The state in `vector0.step` has two parts: `x.core` is the state that you know from `pathK.body`, and `x.v` holds the vector registers. The step of a MOVI has no condition on memory. After it, the register holds the constant, which stands in the theorem as a number of 128 bits.

**A comparison of doubles** writes only the flags. The step names them as `compareFlags a b`, a function of the two numbers that Lean can compute (FpValueCompare.lean): N for less, Z and C for equal, C for greater, C and V if one of them is a NaN. +0 and -0 are equal. This step uses `SimdRecord.atFp` in the place of `Simd.atSnap`: the same, and FPCR = 0. So your statement needs the condition FPCR = 0, and your answer must say so: with another FPCR very small numbers can count as zero, and a program that was linked with `-ffast-math` starts with such an FPCR. For a way of ordinary instructions between two such steps, `SimdRecord.withFp` carries FPCR = 0 along. FPSR may change, and nothing is said about it. [bigger](examples/bigger) is a finished example: FCMPE, CSET and RET for `a > b`. Its statement names the two numbers as `readDouble (Simd.bank s) 0` and `1`, its condition `allowed` is FPCR = 0, and its lemma `selected_gt` turns the flags into the answer of C, also for a NaN.

**From a whole number to a double.** The step of `scvtf d0, d1` puts `doubleOfInt n` into d0, where n is the signed whole number in d1, and the upper half of the register becomes 0. `doubleOfInt n` is the nearest double (FpValueInteger.lean); between two that are equally near it is the one whose last bit is 0. `nearest_spec` says so as a theorem (FpValueNearest.lean). Whole numbers from -2^53 to 2^53 are not rounded at all: `doubleOfInt_exact` (FpValueRound.lean), counted in units of 2^-1074 like `val`. This step also needs FPCR = 0 and uses `atFp`, because FPCR sets the direction of rounding.

You join the steps in the order of the code. Two vector steps: `step0.seq step1`. A way of ordinary instructions must first be brought into the same form. This line does it, and `v` are the vector registers before the way (it doesn't change them):

```lean
SimdRecord.Contract.lift l keeps (fun _ l => path0.body l good det s P t) v
```

[copy4](examples/copy4) shows the rest: it has one load, one store and the return. Its program is [wide.c](examples/wide.c); the first line says how to compile it. [clear8](examples/clear8) clears a struct of 64 bytes: one MOVI, two stores of 32 bytes and the return. Its proof keeps one list of facts from store to store, among them how many pieces of 16 bytes are already 0. So a larger struct needs only more lines of the same kind. [next4](examples/next4) adds 1 to four numbers of 32 bits: one load, one MOVI, one ADD, one store and the return. The step of an ADD says only that the register holds `addV` of the state before it, one number of 128 bits. The theorem `addV_lane` at the start of the example's `Proof.lean` turns that into one sum for each number: every sum wraps in its own width, and nothing carries over into the next number. It isn't in the library yet. Copy it from there; it holds for every form. `addV_high` says that the forms that fill only half of the register (`8b`, `4h` and `2s`) set the other half to 0.

**Copying and clearing a struct: `memory` writes most of the proof.** For a function in which vector registers only carry bytes, [`memory --elf`](memory.md) writes the statement with `WorksVector`, says so in the file and on the screen, and writes one theorem for each vector instruction: `vec0` for instruction 0, beside `way0` for the ordinary ways. What a register holds stands in them as a number: `Bits.pair m.src.a m.src.b` after a load of two fields, `m.src.a` in the lower half. A store cuts it again: `q0.extractLsb' 0 64` is what goes into the first field of 8 bytes. A load of fewer than 16 bytes puts zeros above. For `ldp q0, q1, [x1]`, `stp q0, q1, [x0]`, `ret` this is the whole proof:

```lean
def model (m : Mem) : After := { to := m.src }
theorem result : WorksVector code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => vec0 c (vec1 c (way0 c (by simp [model, Bits.low, Bits.high, Bits.all])))
```

As always with `memory`, the statement asks that a struct that is written lies apart from all others. The compiler's code may also be right if they overlap; this statement doesn't say so. `memory` refuses, with a message: a vector instruction that calculates; one that writes v8 to v15; a store of a vector register that the function hasn't written before (an argument, for example a `double`); an access that hits only a part of a field, or bytes between two fields; the elements of an array; and vector registers together with calls, `stack`, `constants`, `position`, `signed`, `anywhere`, `outStruct` or `outArray`. For these the way by hand above stays open.

**What is different from `Works`.** Three things. Everything else is the same.

1. The caller must supply one thing more: the program may run vector instructions. Ordinary Linux programs may. Most kernel code may not.
2. After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before.
3. Nothing is promised about v0 to v7, v16 to v31 and the upper halves of v8 to v15. They can still hold copies of your data, also of secret data.

**Don't use it for a function that returns `double`, `float`, a vector, or a struct made of these.** C returns them in v0 and the registers after it, and the claim says nothing about these registers. `check` could accept a function with a wrong result. So `check` asks you what the function returns: look at its declaration and add `--result none`, `--result integer` or `--result pointer`. For a struct of integers or pointers: up to 16 bytes it comes back in x0 and x1, so `integer`; a larger one is written to memory, so `none`. The command that `paths` prints at the end doesn't have this option yet: add it yourself. `check` can't compare your answer with the declaration, and it doesn't compare it with your statement: with the answer `.void` in the claim, your theorem doesn't say what the function returns. Parameters of these types arrive in v0 to v7. `CertifiedVector` can't name them. `WorksVector` can: [bigger](examples/bigger) names two doubles in its condition and its answer.

**Take `kept` at most 18**, as in chapter 4. With 20 or more the claim allows a function that destroys x19, although C forbids that. `CertifiedVector` refuses a larger number, `WorksVector` does not, and `Works` doesn't either.

**Calls.** As a rule, `Works` can't be proved for a function that calls one with only `WorksVector`. It needs `WorksVector`, too, and so does every caller above it. A function that itself uses a vector register can't be given with `--assumed` yet: prove it, and give it with `--callee`.

**A caller, step by step.** [copy4_ok](examples/copy4_ok) is a finished example: a function that saves x29 and x30, calls `copy4` and returns 0. Its proof has the same parts as this list.

1. Prove the called function first, with all its files. Then run `paths` for the caller with `--callee copy4`. Don't choose the claim text from `listing` alone: it looks at one function only, so it can say that `Calls` or `Works` is possible for the caller. `paths` with `--callee` looks at the called functions, too, and says that you need `WorksVector`.
2. In the statement, name the code of the called function as `OpenDoor.copy4.code`. If you give it a name of your own, `check` refuses the statement.
3. The way up to the BL: `path0.body`, brought into the form with vector registers by `Contract.lift`. Write one small lemma for each thing that you need later: the stack pointer, the registers, which bytes have changed, and what the stack slots hold.
4. The call: `PathCall.callWorksVector` with the `result` of the called function. For every state `v` at its first instruction you must prove two things: `Supplied`, the conditions of its theorem, and that all memory that it may touch belongs to yours. Its pointers come from `enter.argAt`. Hand on a struct that it reads or updates with `PathCall.passNow`, and one that it only fills with `PathCall.passFill`. If it uses stack, see `lend` and `lent_inside` in `JointStack.lean`; `copy4` uses none.
5. After the call you have a state `w` and `Left`, what holds after the call. `Left.away`: memory that lies apart from all that it writes is as before, for example your stack slots. `PathCall.wrote`: what a struct holds that it has written. `Left.saved`: the registers that it must keep.
6. The way behind the BL: `path1.body` from `w`, by `Contract.lift` again. `PathCall.nextSnap` gives the state that it starts from. Then `SimdRecord.finish` for the RET, with the three pieces joined by `append`.

In the example state both functions must be in memory. `Layout.plan` finds the address of a function from its instructions, so it needs a small case split, see `place` and `widths` in [Example.lean](examples/copy4_ok/Example.lean).

**Words for your letter.** Put them beside the other points of chapter 11, and change the name:

> `copy4` uses vector registers. The theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything, also copies of your data. If the data is secret, somebody has to clear them; the theorem does not say that this happens. A function that calls `copy4` and keeps something in another vector register over the call is not covered.

**Every run.** Your theorem says that there is a run with this result. That every run without interruption ends with it follows from your theorem, and you prove nothing again. Add the line `public import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd` behind the other imports of `Proof.lean`, and this line before the line `end OpenDoor.NAME`:

```lean
theorem every_run : type_of% (Claim.Memory.WorksVector.always result) := Claim.Memory.WorksVector.always result
```

If `result` is a `CertifiedVector`, write `Claim.Memory.CertifiedVector.everyRun` in both places. [every-run.md](every-run.md) says what you may tell the person, and that `check` does not show this second theorem.

**Not covered.** Interrupted calls: the second way in [every-run.md](every-run.md) doesn't work for this claim yet. Loops with vector registers, floating-point arithmetic, and functions that call memcpy, memset or memcmp with `--library`. As with `Works`, the claim doesn't show that the function lowers SP before it writes below it.
