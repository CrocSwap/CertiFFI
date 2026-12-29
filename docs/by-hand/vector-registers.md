# Functions that use vector registers

Compilers often copy a struct through vector registers. gcc 13.3 with -O2 turns `*to = *from` for a struct of 32 bytes into `ldp q0, q1, [x1]`, `stp q0, q1, [x0]`, `ret`. The claim text `Works` can't be proved for such a function: it promises that all vector registers stay as they were. For these functions there is `WorksVector`. `listing` tells you when you need it.

**Which instructions.** LDR and STR at a fixed offset, LDUR and STUR, LDP and STP at a fixed offset, for the registers b, h, s, d and q (pairs: s, d and q). Also MOVI in all its forms, which fills a register with a constant. Compilers use it to clear a struct, for example `movi v0.4s, #0` and then `stp q0, q0, [x0]`. And the vector ADD for whole numbers, for example `add v0.4s, v0.4s, v1.4s`, in these forms: 8 or 16 numbers of 8 bits, 4 or 8 of 16 bits, 2 or 4 of 32 bits, 2 of 64 bits. Not the form for a single number, `add d0, d1, d2`. No other arithmetic (also not SUB), no other vector instruction (also not MVNI, or FMOV with a constant), and no form that changes the pointer.

**How the proof goes.** `paths` writes one theorem for each load or store of a vector register, for each MOVI and for each ADD: `vector0.step` for instruction 0. The ways between them are `pathK.body`, as in every other function. A way ends before such an instruction, and the next one starts behind it. The state in `vector0.step` has two parts: `x.core` is the state that you know from `pathK.body`, and `x.v` holds the vector registers. The step of a MOVI has no condition on memory. After it, the register holds the constant, which stands in the theorem as a number of 128 bits.

You join the steps in the order of the code. Two vector steps: `step0.seq step1`. A way of ordinary instructions must first be brought into the same form. This line does it, and `v` are the vector registers before the way (it doesn't change them):

```lean
SimdRecord.Contract.lift l keeps (fun _ l => path0.body l good det s P t) v
```

[copy4](examples/copy4) shows the rest: it has one load, one store and the return. Its program is [wide.c](examples/wide.c); the first line says how to compile it. [clear8](examples/clear8) clears a struct of 64 bytes: one MOVI, two stores of 32 bytes and the return. Its proof keeps one list of facts from store to store, among them how many pieces of 16 bytes are already 0. So a larger struct needs only more lines of the same kind. [next4](examples/next4) adds 1 to four numbers of 32 bits: one load, one MOVI, one ADD, one store and the return. The step of an ADD says only that the register holds `addV` of the state before it, one number of 128 bits. The theorem `addV_lane` at the start of the example's `Proof.lean` turns that into one sum for each number: every sum wraps in its own width, and nothing carries over into the next number. It isn't in the library yet. Copy it from there; it holds for every form. `addV_high` says that the forms that fill only half of the register (`8b`, `4h` and `2s`) set the other half to 0.

**What is different from `Works`.** Three things. Everything else is the same.

1. The caller must supply one thing more: the program may run vector instructions. Ordinary Linux programs may. Most kernel code may not.
2. After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before.
3. Nothing is promised about v0 to v7, v16 to v31 and the upper halves of v8 to v15. They can still hold copies of your data, also of secret data.

**Don't use it for a function that returns `double`, `float`, a vector, or a struct made of these.** C returns them in v0 and the registers after it, and the claim says nothing about these registers. `check` could accept a function with a wrong result. So `check` asks you what the function returns: look at its declaration and add `--result none`, `--result integer` or `--result pointer`. For a struct of integers or pointers: up to 16 bytes it comes back in x0 and x1, so `integer`; a larger one is written to memory, so `none`. The command that `paths` prints at the end doesn't have this option yet: add it yourself. `check` can't compare your answer with the declaration, and it doesn't compare it with your statement: with the answer `.void` in the claim, your theorem doesn't say what the function returns. Parameters of these types arrive in v0 to v7. `CertifiedVector` can't name them. We have not tried it with `WorksVector`.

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
