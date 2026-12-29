# An array on the function's own stack, at a computed place

For code such as `t[n++] = c;`, `c = t[--n];` or `h[x & 15] += 1;`, where `t` or `h` is a local array and the place is computed. The command `memory` does not write these ways yet, so you write the
loop proof yourself, with the rules in `CertiFFI/Card/Entry/CallSafety/LocalIndex.lean`. `paths` takes such functions as they are.

The example is [digits](examples/digits), from [digits.c](examples/digits.c): it writes the octal digits of a number into a local buffer, last digit first, and copies them backwards into the caller's array. The first lines of digits.c say how to compile it. Then:

```
python3 -B -m tools.open_door.listing --elf digits.elf --function digits --out work
python3 -B -m tools.open_door.paths   --elf digits.elf --function digits --cut 4 --cut 16 --out work
```

The cuts stand at the beginning of the two loops.

**What a person gets wrong about `digits`, so say it in your answer:** the caller must always supply 20 bytes that can be read and written, also when only one digit comes. And for x from 2^60 on the highest digits are missing: 20 octal digits hold only 60 bits.

**The claim is `Claim.Memory.Works`, as for other functions.** The local array does not appear in it: it lies inside the bytes of stack that the caller lends. Tell the person that these bytes are changed, and
that the function does not clear them.

## The one fact to carry through the loop

`LocalRow s N V k size xs` says: in the memory `V`, `k` bytes above the lowest of the `N` lent bytes, stand the elements `xs`, each of `size` bytes. `s` is the state at the call, so nothing changes when the
function moves SP. `xs` may be only the part that is filled. Its length stays a variable: don't list the elements, and don't split the proof by the index.

| You need | Rule |
|---|---|
| a buffer that is still empty | `LocalRow.empty` |
| one more element behind the last one, `t[n++] = c` | `push` |
| an array that nobody has filled yet | `unknownEntry` at the entry, `unknownAt` later. They give SOME list. Nothing may depend on its elements |
| the two conditions of a load, or of a store | `load`, `access` |
| the array after a store at place `i` | `store`. It gives `xs.set i x` |
| a vector store, or `stp`, that fills several elements | `wide`, `wideStore` |
| what a store left alone: saved registers, a second local array, the caller's arrays and structs, all the rest | the second half of `store`, `push` and `wide` is `Wrote`; then `Wrote.cell`, `.slot`, `.row`, `.array`, `.block`, `.others` |
| the front or the back of an array, or two joined | `take`, `drop`, `append` |
| the address in the form `… + BitVec.ofNat 64 (k + size * i)` | `regX` for `[x1, x2, lsl #3]`, `regU` for `w2, uxtw`, `regS` and `regSFrom` for `w2, sxtw`, `walk` and `previous` for a pointer that walks |
| a called function that gets the array and its length in a register | `callLocalCount`, then `readBack` or `updateBack` |

## In which order

1. Draw the stack, counted from its lowest byte. For `digits`: 0 to 7 nothing, 8 to 27 the buffer, 28 to 31 nothing. So `N = 32`, `k = 8`, `size = 1`.
2. Write the invariant as a structure: SP, the registers in the words of the model (`x0 = ds.length`), and `LocalRow s 32 V 8 1 ds`. In the example these are `Fill` and `Copy`.
3. For each instruction that touches the array, prove its address first, as a theorem of its own (`Fill.loc`, `Copy.loc`).
4. Prove one round (`Fill.advance`, `Copy.advance`), then the loop by induction.
5. **Prove the bound of the index.** It must come from the code, or stand as a condition in the claim. In `digits` it is `n < 20`, from the test in the loop. If no proof of the bound exists, the function may write past
   its array. Then tell the person, and see [false-claim.md](false-claim.md).

**If Lean runs out of memory** when it compares registers late on a long path: prove small theorems about one register, for ANY state (`stageRegs`, `moreRegs` in `Regs.lean`), and rewrite with them.

## A trap

`StackGiven` alone does not say that a byte of the stack can be read back before it was written. That it holds something comes from the entry (`At`), which every claim supplies. So use `unknownEntry` or `unknownAt`,
and don't try to prove such a row from `StackGiven`: for that there is a counterexample.
