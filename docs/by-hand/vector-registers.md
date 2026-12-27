# Functions that use vector registers

Compilers often copy a struct through vector registers. gcc 13.3 with -O2 turns `*to = *from` for a struct of 32 bytes into `ldp q0, q1, [x1]`, `stp q0, q1, [x0]`, `ret`. The claim text `Works` can't be proved for such a function: it promises that all vector registers stay as they were. For these functions there is `WorksVector`. `listing` tells you when you need it.

**Which instructions.** LDR and STR at a fixed offset, LDUR and STUR, LDP and STP at a fixed offset, for the registers b, h, s, d and q (pairs: s, d and q). No arithmetic, no other vector instruction, and no form that changes the pointer.

**How the proof goes.** `paths` writes one theorem for each load or store of a vector register: `vector0.step` for instruction 0. The ways between them are `pathK.body`, as in every other function. A way ends before such an instruction, and the next one starts behind it. The state in `vector0.step` has two parts: `x.core` is the state that you know from `pathK.body`, and `x.v` holds the vector registers.

You join the steps in the order of the code. Two vector steps: `step0.seq step1`. A way of ordinary instructions must first be brought into the same form. This line does it, and `v` are the vector registers before the way (it doesn't change them):

```lean
SimdRecord.Contract.lift l keeps (fun _ l => path0.body l good det s P t) v
```

[copy4](examples/copy4) shows the rest: it has one load, one store and the return.

**What is different from `Works`.** Three things. Everything else is the same.

1. The caller must supply one thing more: the program may run vector instructions. Ordinary Linux programs may. Most kernel code may not.
2. After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before.
3. Nothing is promised about v0 to v7, v16 to v31 and the upper halves of v8 to v15. They can still hold copies of your data, also of secret data.

**Don't use it for a function that returns `double`, `float`, a vector, or a struct made of these.** C returns them in v0 and the registers after it, and the claim says nothing about these registers. `check` could accept a function with a wrong result. So `check` asks you what the function returns: look at its declaration and add `--result none`, `--result integer` or `--result pointer`. For a struct of integers or pointers: up to 16 bytes it comes back in x0 and x1, so `integer`; a larger one is written to memory, so `none`. `check` can't compare your answer with the declaration, and it doesn't compare it with your statement: with the answer `.void` in the claim, your theorem doesn't say what the function returns. Parameters of these types arrive in v0 to v7. `CertifiedVector` can't name them. We have not tried it with `WorksVector`.

**Take `kept` at most 18**, as in chapter 4. With a larger number the claim allows a function that destroys x19, although C forbids that. `CertifiedVector` refuses a larger number, `WorksVector` does not, and `Works` doesn't either.

**Calls.** As a rule, `Works` can't be proved for a function that calls one with only `WorksVector`. It needs `WorksVector`, too, and so does every caller above it. A function that itself loads or stores a vector register can't be given with `--assumed` yet: prove it, and give it with `--callee`.

**The step of the call** is `PathCall.callWorksVector`. We have no finished example of such a caller yet. We have only tried that the parts fit, for a function that saves x29 and x30, calls `copy4` and returns 7. The order was:

1. `path0`, brought into the form with vector registers by `Contract.lift`, up to the BL.
2. `PathCall.callWorksVector` with the `result` of the called function. It gives you the state `w` after the call, and `Left`: what the call has left alone, for example the stack pointer, and your saved registers in memory if they lie outside the bytes that the called function may write.
3. `path1` from `w`, by `Contract.lift` again. `PathCall.nextSnap` gives the state that it starts from.
4. `SimdRecord.finish` for the RET, with the three pieces joined by `append`.

What the function owes the called one (its memory, the stack) we left open there. You have to prove it.

**Words for your letter.** Put them beside the other points of chapter 11, and change the name:

> `copy4` uses vector registers. The theorem holds only if the program may run vector instructions. Ordinary Linux programs may, most kernel code may not. After the call, d8 to d15 (the lower halves of v8 to v15) are as before. All the rest of the vector registers may hold anything, also copies of your data. If the data is secret, somebody has to clear them; the theorem does not say that this happens. A function that calls `copy4` and keeps something in another vector register over the call is not covered.

**Not covered.** Every run, and interrupted calls: the two ways in [every-run.md](every-run.md) don't work for this claim yet. Loops with vector registers, floating-point arithmetic, and functions that call memcpy, memset or memcmp with `--library`. As with `Works`, the claim doesn't show that the function lowers SP before it writes below it.
