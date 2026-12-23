# Check one AArch64 function

**One first run took about 15 minutes.** Allow time for dependencies on a cold Lake cache. Before invoking Lake, the runner parses the header, checks the ELF and generates source for the function and its concrete examples. Lean still has to check the proofs. Keep the build products for later runs.

Use Python 3 and the pinned Lean toolchain in the root of a clean CertiFFI checkout. Keep your ELF, author file and output outside the checkout. Set `FROZEN` to the supplied full commit hash and `D` to the absolute path of your input directory.

## Try a word sum

Save this file as `Total.lean` for a function whose ELF symbol is `total`. The tool adds the imports. The prefix equation describes the accumulator after the first part of the array has been consumed.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64
def sumWords (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => sumWords p
  models sumWords
```

```sh
PYTHONPATH=tools python3 -B -m walk_gen.safety.matrix \
  --head "$FROZEN" --elf "$D/demo.elf" --author "$D/Total.lean" \
  --out "$D/total-pass1" --pass 1
```

Run one command at a time. Each output directory must be new. The runner keeps evidence there and removes its temporary Lean source directory. If an earlier run with the same author file was interrupted, the next run moves the leftover generated sources into `interrupted/` in the new output directory. It refuses to move tracked files, links or unexpected entries.

## Accepted inputs

| Part | What to supply |
| --- | --- |
| ELF | Static little-endian AArch64 ELF64 executable. Give the symbol an explicit nonzero size in the symbol table. Its bytes must lie in executable text and in one matching executable load segment. No unresolved text relocations. |
| Link address | Four-byte aligned instructions. Concrete examples use a 48-bit virtual address space. Text can start at `0x80000000` and cross page boundaries. |
| Layout | One `layout Demo from image using AAPCS64` line and one `certify Demo.symbol` declaration. Match the symbol exactly. You can split the header across lines. |
| Registers | Use X0 through X17 for a single argument, array bounds and the result. For two to eight scalar arguments use distinct registers in X0 through X7. Usually the result is in X0. Frame zero, X18 through X30 and SP preserved. Return with RET X30. |
| Scalar | A single straight path through all words. Supply one to eight scalar arguments in model order. Use U8, U16, U32 or U (W also denotes 64 bits), or spell out BitVec 8, 16, 32 or 64. Each operation must have a supported value reduction. No memory access. |
| Read-only reduction | One read-only array. Give the pointer and a distinct register holding either an element count (`length`) or the address just past the final element (`endAt`). Match the actual load width. Use U8, U16 or U32 for 8, 16 or 32 bits and U or W for 64 bits. The parser rejects unknown element names. Define the chosen abbreviation in your file or give the explicit BitVec type. Arrays require a word result. |
| Search | One or two read-only arrays read side by side, with a loop that may leave at the first element where a test holds. No loop clause. See [Searches that stop early](#searches-that-stop-early). |
| Reduction loop | One literal-initialized accumulator. Empty input must return the seed. Each body path reads one element, advances one element and updates the accumulator. The checker needs proofs for the empty, entry, back and exit paths. |
| Control flow | The checker decodes every word, including unreachable padding. Branch and fallthrough targets stay inside the declared symbol. A trailing NOP after RET can therefore fail. |

A valid header alone does not guarantee that the instructions are supported. Common gaps include a comparison feeding CSET or CSEL, a conditional increment (CINC), a second comparison inside a loop and an unsupported loop guard. Even a recognized load can leave a generated proof gap, as seen with one byte XOR loop. Stores outside the supported array forms, stack frames and calls need additional contracts. BR and BLR require a proven target set. The checker excludes SB, MRS, MSR and immediate MSR without a DIT/SSBS envelope. Pre-indexed LDP lacks a recorded step. Reached STURB also fails the recorded checks. Each executed NOP (HINT #0) costs one step and preserves the flags. A branch that skips padding incurs no steps for the skipped words. The overlapping add and fixed four-word emitters do not support executed NOPs.

## Searches that stop early

Use this form for a loop that reads one element of each array per visit and leaves at the first element where a test on the data holds, or when the count is used up. Examples are comparing two buffers, finding a value, and testing whether all or any elements satisfy a condition. Leave out the `loop` clause. There is no invariant to supply.

```lean
abbrev U8 := BitVec 8
abbrev U32 := BitVec 32
def compareBytes : List U8 → List U8 → U32
  | x :: xs, y :: ys => if x = y then compareBytes xs ys else x.setWidth 32 - y.setWidth 32
  | _, _ => 0
layout Demo from image using AAPCS64
certify Demo.o03 (a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2)
  returns U32 @ x0 frame 0 keeps abi
  models compareBytes
```

The checker leaves one goal about lists. For this function, from each of six compiler settings, it is

```text
∀ a b, a.length = b.length →
  Exit.first2 (fun x y => x != y) (fun x y => x.setWidth 32 - y.setWidth 32) 0 a b = compareBytes a b
```

`first2 hit found last` walks both lists and returns `found x y` at the first pair where `hit x y` holds, or `last` if there is none. `first` does the same for one list. A result that depends on the position is stated with `List.findIdx`, which returns the length if nothing is found. Pass 1 compares the two functions one element at a time. It closes recursive models and models built from `List.all`, `List.any`, `List.find?`, equality or membership when each step simplifies. A model with an accumulator usually needs a lemma in pass 2. The hypothesis about the lengths is named `same`.

| Part | What to supply |
| --- | --- |
| Arrays | One or two arrays of U8, U16, U32 or U elements, listed first. Two counted arrays name the same length register. An end pointer is given on the first array with `endAt`. The second array then says `sameLength a`, where `a` is the name of the first. Both arrays must be readable over the full length, even past the element where the loop stops. |
| Scalars | Any scalar arguments follow the arrays. Declare their types as usual. The test and the result must not depend on register bits above the declared width. |
| Result | `returns U32 @ x0` or `returns I32 @ x0` for the low 32 bits, `returns x0` for 64 bits. Both 32-bit names denote `BitVec 32`. Define the one you use. Use `BitVec.toInt` in the model to speak about a signed value, or `BitVec.ofInt 32` to return an integer such as `x.toNat - y.toNat`. |
| Returned pointer | `returns ptr a @ x0` if the function returns the address of the element it found, or the end of array `a` if there is none. The model gives the position as a `Nat`, with the length for a missing value. `returns ptr a @ x0 or null` is the form with a null pointer. The model then gives an `Option Nat`. |

A position with a sentinel for a missing value:

```lean
def find32 (xs : List U32) (k : U32) : U :=
  match xs.findIdx? (· == k) with
  | some i => BitVec.ofNat 64 i
  | none => -1
certify Demo.find32 (a : roArray U32 @ x0 length x1) (k : U32 @ x2)
  returns x0 frame 0 keeps abi
  models find32
```

A function like `memchr`:

```lean
def search (xs : List U8) (k : U8) : Option Nat := xs.findIdx? (· == k)
certify Demo.find_byte (a : roArray U8 @ x0 length x1) (k : U8 @ x2)
  returns ptr a @ x0 or null frame 0 keeps abi
  models search
```

An end pointer and a second array of the same length:

```lean
def equal (xs ys : List U32) : U32 := if xs = ys then 1 else 0
certify Demo.equal (a : roArray U32 @ x0 endAt x1) (b : roArray U32 @ x2 sameLength a)
  returns U32 @ x0 frame 0 keeps abi
  models equal
```

The certificate states the exact number of steps as a function of the first index where the test holds. The examples run an empty input, an input that leaves at its second element and an input that is read to the end.

The checker refuses, with the instruction and path: running totals next to the search, stores, more than one data test per visit, more than two exits, tests of the sign of a difference, tests that depend on the position, steps of more than one element and 32-bit counts. It also refuses a returned address that is neither the matching element nor the declared end or null. A post-indexed halfword load (LDRH with writeback) has no recorded step yet.

## Written arrays

Each example below is a separate author file. Replace the symbol after `Demo.` with the function name in the ELF. Use distinct argument registers X0 through X7 and a zero frame. Counted arrays share one element count. Give every span a nonwrapping exclusive end at most 2^55. The destination needs normal write permission for the declared stores.

### Copy or fill bytes

A `woArray` grants writes without relying on the original contents. Copy reads exactly as many source bytes as the destination can hold. The two spans must be disjoint. The returned pointer equals the original destination, including for empty input.

```lean
abbrev U8 := BitVec 8
def copyBytes (_n : Nat) (xs : List U8) := xs
layout Demo from image using AAPCS64
certify Demo.o01 (dst : woArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2)
  returns ptr dst @ x0 disjoint dst src frame 0 keeps abi
  models copyBytes
```

Fill uses the low eight bits of the value register. Its model receives the count and the byte.

```lean
abbrev U8 := BitVec 8
def fillBytes (n : Nat) (value : U8) := List.replicate n value
layout Demo from image using AAPCS64
certify Demo.o02 (dst : woArray U8 @ x0 length x2) (value : U8 @ x1)
  returns ptr dst @ x0 frame 0 keeps abi
  models fillBytes
```

### Add words in place

Use four-byte aligned pointers to initialized words. Read the source in order. A source word inside the destination is represented by its index, so a later read sees any earlier write. A source word outside it is a literal. For example, with initial memory `[1, 2, 3, 4]`, destination at word 1 and source at word 0, three additions produce `[3, 6, 10]` in the destination.

```lean
abbrev U32 := BitVec 32
def addForward (xs : List U32) (ys : List (U32 ⊕ Fin xs.length)) :=
  ys.zipIdx.foldl (fun acc (src, i) =>
    let b := match src with
      | .inl v => v
      | .inr j => acc[j.val]?.getD 0
    acc.set i (acc[i]?.getD 0 + b)) xs
layout Demo from image using AAPCS64
certify Demo.o04 (a : rwArray U32 @ x0 length x2) (b : roArray U32 @ x1 length x2)
  returns void overlap a b frame 0 keeps abi
  models addForward
```

### Update four words

Use `fixed 4` for an initialized, four-byte aligned array of four 32-bit words. The contract grants four- and eight-byte accesses at word-aligned offsets within the 16 bytes. The value equation only needs to hold for lists of length four.

```lean
abbrev U32 := BitVec 32
def quarter (xs : List U32) :=
  let a := xs[0]?.getD 0 + xs[1]?.getD 0
  let d := (xs[3]?.getD 0 ^^^ a).rotateLeft 16
  let c := xs[2]?.getD 0 + d
  let b := (xs[1]?.getD 0 ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  [a,b,c,d]
layout Demo from image using AAPCS64
certify Demo.o12 (p : rwArray U32 @ x0 fixed 4) returns void frame 0 keeps abi
  models quarter
```

## More author files

Start each file with the same `abbrev U` and `layout` lines as above. Choose one of the following bodies. Models can share the symbol's basename. Qualify namespaced models and make the type abbreviations visible.

### One word

```lean
def plusOne (x : U) := x + 1
certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models plusOne
```

### Two arguments

For a function that subtracts X0 from X2, list X2 first to pass it as the first model argument.

```lean
def difference (x y : U) := x - y
certify Demo.diff (x : U @ x2) (y : U @ x0) returns x0 frame 0 keeps abi
  models difference
```

### Narrow inputs and result

```lean
abbrev U32 := BitVec 32
def first (x : U32) (_y : BitVec 8) := x
certify Demo.first (x : U32 @ x0) (y : BitVec 8 @ x1) returns U32 @ x0 frame 0 keeps abi
  models first
```

The model sees only the declared low bits. The value proof must work for every choice of upper input bits, even on an unused argument. For example, passing X0 through unchanged cannot establish that an 8-bit input was zero-extended to 32 bits. The result form `returns U32 @ x0` constrains the low 32 bits of X0. Use `returns x0` for all 64 bits. Both forms preserve X18 through X30, SP and the memory view. A word result can give a stronger guarantee when the function writes only the result register.

### Bytes

```lean
abbrev U8 := BitVec 8
def orAll (xs : List U8) : U := xs.foldl (fun m b => m ||| b.setWidth 64) 0
certify Demo.or_bytes (xs : roArray U8 @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => orAll p
  models orAll
```

### Halfwords with an end pointer

```lean
abbrev U16 := BitVec 16
def sum16 (xs : List U16) : U := xs.foldl (fun s x => s + x.setWidth 64) 0
certify Demo.sum16 (xs : roArray U16 @ x0 endAt x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => sum16 p
  models sum16
```

### 32-bit elements

```lean
abbrev U32 := BitVec 32
def polyHash (xs : List U32) : U := xs.foldl (fun h w => h * 31 + w.setWidth 64) 0
certify Demo.poly (xs : roArray U32 @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => polyHash p
  models polyHash
```

## When a value goal remains

Pass 1 ends at `models NAME`. Do not add lemmas, proofs or simp attributes. The runner tries the default value tactics. A generation gap occurs before the value proof. Adding a lemma cannot fix it.

When Lean reports an unsolved goal, the console can show the remaining expression. In pass 2 this may be a goal inside one of your value lemmas. Look in `Author-errors.txt` for the context when available, or `Author.log` for the full trace. If Lean rejects the proof in `Gen.Image`, the checker generated a faulty proof. Report its log to the tool owner.

### Array example

In one build of `poly`, Lean left this equality. Here `h` abbreviates the fold over the consumed prefix and `w` the current element widened to 64 bits.

```text
⊢ (h <<< 5) + (w - h) = w + 31#64 * h
```

The code multiplies by 31 using a shift and subtraction. For pass 2 leave the definition, layout, ABI and invariant unchanged. Replace the last line with

```lean
  models polyHash by
    all_goals first | rfl | (simp only [polyHash, List.foldl_append, List.foldl_cons, List.foldl_nil]; grind)
```

Run with `--pass 2` and a fresh output directory. Pure value lemmas may precede `certify`. Keep registers, addresses, flags and machine steps out of those lemmas. When comparing compilers use identical author files within each pass, check the author hashes in `before.json` and count proof-bearing lines and net added lines separately per function.

### Scalar example

The checker calls the generated expression `Demo.round_up16.scalarValue` for a scalar declared as `Demo.round_up16`. For code that adds 15 and masks off the low four bits, this pass-2 example aims to prove agreement with the model. The model rounds the unsigned input up to a multiple of 16, then takes the low 64 bits. The largest 15 inputs return zero. To try pass 1 first, omit the three theorems and end at `models roundUp16`.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64

theorem maskBit : ∀ i (h : i < 64), (18446744073709551600#64)[i] = decide (4 ≤ i) := by decide
theorem mask16 (y : U) : y &&& 18446744073709551600#64 = (y >>> 4) <<< 4 := by
  ext i hi
  rw [BitVec.getElem_and, maskBit i hi]
  simp
  grind
theorem roundEq (x : U) :
    x + 15 &&& 18446744073709551600#64 = BitVec.ofNat 64 (16 * ((x.toNat + 15) / 16)) := by
  rw [mask16]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

def roundUp16 (x : U) : U := BitVec.ofNat 64 ((x.toNat + 15) / 16 * 16)
certify Demo.round_up16 (x : U @ x0) returns x0 frame 0 keeps abi
  models roundUp16 by
    all_goals simp [Demo.round_up16.scalarValue, roundUp16, BitVec.add_comm,
      BitVec.mul_comm, Nat.mul_comm, CertiFFI.Card.Entry.CallSafety.Scalar.mask_low,
      CertiFFI.Card.Entry.CallSafety.Scalar.low_const,
      CertiFFI.Card.Walk.WordResult.low_widen] <;> exact roundEq _
```

The equality behind the last step is `(x + 15) &&& 18446744073709551600 = BitVec.ofNat 64 (16 * ((x.toNat + 15) / 16))`. The lemmas show how the mask implements a shift right and back, then relate those shifts to division and multiplication.

## Reading the result

The command succeeds only after Lean checks the conditional certificate, concrete executions and the imported theorems' axiom inventories. Read `result.json` for the stage, timings and evidence files.

For each starting state, access plan and environment that satisfy the premises, Lean proves there is a run to the return address. The function must be loaded at the declared addresses with a valid entry state and access plan. `Safe` places code in the allowed region. Every instruction starts away from the return target and ends at or below 2^55. All four bytes and their tagged aliases are protected from permitted writes. `CodeDet` means each code address has a unique instruction word. X30 must hold the return address below 2^55. A read-only array must be readable, aligned to the element size and have a nonwrapping exclusive end at most 2^55. For writes, supply the permissions and initial values described above. The caller supplies any declared length or end address. The run gives the stated result, preserves the promised registers and has the specified step count and recorded accesses.

The witnesses show that these assumptions can actually hold together. The checker constructs one scalar execution, or empty and singleton runs for variable-length arrays. A search has an empty, an early and a full run. Overlap also has a three-word example with live reads. The fixed case uses one four-word run. These examples do not establish that a particular deployment or caller satisfies the assumptions.

| Where it stopped | Meaning and next step |
| --- | --- |
| Inventory | Check the full commit, tracked changes, input files and output location. |
| Declaration | Check the layout, argument types, distinct registers, frame and proof syntax for the selected pass. |
| Generation (ELF or symbol) | Check architecture, static linkage, symbol name and size, section flags, mapping and relocations. |
| Generation | Read `reason` in `result.json`. A structured gap also identifies the instruction, phase and any available paths. Match access width and bound to the listing. Report unsupported instructions or control flow with that path. |
| Witness generation | The concrete placement or example inputs cannot be constructed. Check the reported address interval and layout. |
| Toolchain | Check the pinned versions using `lake --version` and `lean --version`. |
| Gen.Paths or Gen.Image | Check the log for a build problem or a generated proof gap. Save the log and generated Lean for the tool owner. |
| Author | Read the compact error or `Author.log`. Check the model first. For a true residual equality try a pure pass-2 proof. |
| Gen.Witnesses or axiom probe | No complete certificate was accepted. Keep the output directory and report the failing command. |
