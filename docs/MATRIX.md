# Check one AArch64 function

Use Python 3 and the pinned Lake toolchain at the clean, frozen CertiFFI root. Each linked little-endian ELF64 needs a named, sized function in executable text. Keep inputs outside the checkout.

Page one excludes system instructions (SB, MRS, MSR and immediate MSR) that require a DIT/SSBS envelope. BL needs a callee contract. BR and BLR need a proven target set. Pre-indexed LDP currently lacks a step theorem. A reachable NOP fails the recorded non-raiser check. The checker also rejects reachable STURB instructions because a recorded proof exceeded the kernel memory budget.

The checker decodes every word in the declared function extent, including unreachable padding. All branch and fallthrough targets must stay within that extent. For example, a trailing NOP after RET fails because its fallthrough leaves the function. The interface check rejects stores anywhere in the listing and allows loads only for array inputs. Scalar functions must have one path that visits every word in order through RET.

## Author file

Save this example as `Total.lean`. The command supplies imports and opens the generated namespace. Describe the ABI and result. For an array, also describe the accumulator after consuming a prefix `p`.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64
def sumWords (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => sumWords p
  models sumWords
```

For a scalar, keep the first two lines and replace the rest with

```lean
def plusOne (x : U) := x + 1
certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models plusOne
```

Declare one symbol with the header on one line. Preserve the supplied definition, including multiline text. A model can share the symbol’s basename (`Demo.total`, `models total`). For a namespaced model use its qualified name and open its namespace for `U`.

## Two passes

Set `FROZEN` to the supplied full commit and `D` to your input directory. Give each run an absent output path outside the checkout. It may be under `D`. Run serially. The command removes temporary Lean sources. Leave Lake build products in place.

```sh
PYTHONPATH=tools python3 -B -m walk_gen.safety.matrix \
  --head "$FROZEN" --elf "$D/demo.elf" --author "$D/Total.lean" \
  --out "$D/total-pass1" --pass 1
```

**Pass 1** ends at `models NAME`, without user proofs, lemmas or simp attributes. For arrays the checker appends `by all_goals first | rfl | simp [NAME, List.foldl_append, BitVec.xor_comm, BitVec.add_comm, BitVec.mul_comm]`. Scalar proofs start directly with simplification. They unfold the generated scalar value and simplify low-word masks, subtraction, OR, constants and widening with `Scalar.mask_low`, `Scalar.low_sub`, `Scalar.low_or`, `Scalar.low_const` and `WordResult.low_widen`. They also use `Scalar.shiftFactor` and `BitVec.or_comm` before trying `grind only` on remaining goals.

**Pass 2** permits pure value lemmas before `certify` and a value proof after the model name. For example, append ` by all_goals simp [sumWords, List.foldl_append]` to the array example’s last line. Keep the model, ABI and invariant unchanged. Use the revised file, fresh output and `--pass 2`. Count added proof lines separately per function. No proofs about registers, addresses, flags or execution steps.

## Evidence

Use one unchanged author file across compilers per pass. Check matching author hashes in `before.json`. Exit zero requires a conditional certificate, concrete witnesses (scalar or empty and singleton arrays) and imported axiom checks. Inspect `result.json`, generated Lean and command logs. Report the first failing stage and reason, distinguishing unsupported cases, infrastructure failures and wrong results. Note any missing instructions.
