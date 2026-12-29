# Functions that read or write memory: describe it once

For structs, arrays, pointers that stand in a struct, and pointers into an array. You describe the memory in a few lines. The command `memory` writes the statement for your model and proves every load and store for it. **In your proof you see values and questions such as `i < length`, no addresses.**

It does not fit yet: a value on the function's own stack that is read with another size than it was written, or with an index register, a local variable whose address is stored in memory or returned, values on its own stack together with an assumed function, a load that keeps the sign from the function's own stack or from a table in the program file, a load or store with an index register and `sxtx`, an index register of 32 bits that counts bytes, an array whose length is only the distance of two pointers, a load at a computed place inside a struct, a load of 2, 4 or 8 bytes at once from an array of smaller elements (compilers join comparisons of neighbouring bytes this way), an array whose length stands in memory with the high byte first (big-endian; `Works` has no form for that either), a list of structs, calls of functions outside your program. The command refuses these and names the instruction. Then use [followed-pointer.md](followed-pointer.md).

**Vector registers.** With `--elf` the command refuses a function that uses them, and names the instruction. Without `--elf` it still writes the statement and the rules for the memory. Write `WorksVector` in place of `Works` in `Proof.lean` and leave the rest of the printed statement as it is. Then prove the ways and the example by hand, see [vector-registers.md](vector-registers.md). If a field has `position`, `check` refuses this for now.

## The steps

The example is this function. Lean has checked its proof, and `check` ends with `CHECKED, NOT A PASS`: the result is a Lean theorem, not a pass of the tool. All its files, with the letter: [examples/log_add](examples/log_add).

```c
struct log { struct count *full; uint64_t *buf; uint64_t *next; uint32_t cap; };
void log_add(struct log *l, uint64_t v) { for (uint32_t i = 0; i < l->cap; i++) l->buf[i] += v; }
```

**1. Describe the memory**, in a file `log_add.mem`:

```
struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24]
memory (l : roStruct Log @ x0) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1) returns void
```

| You write | It means |
|---|---|
| `roStruct`, `rwStruct`, `roArray`, `rwArray` | only read, or read and written |
| `outStruct` | a struct that the function fills, without looking at what stood there before. On every path it must write every field before the return. It may read a field back only as a whole, and only if this field was written before on every path to the read, by the function or by one that it called. Not together with `or null`, not in `requires`, not with `assumes`, and no pointer, length or position may come from it. A caller may hand over a local struct in which nothing is written yet. What stood there before the call is unknown: a statement that uses it can't be proved. |
| `outArray` | an array that the function fills, without looking at what stood there before. On every path it must write every element before the return. It may read an element back only as a whole, and only if this element was written before on every path to the read, by the function or by one that it called. Either a fixed length of at most 16, written element by element, or any length, written by a loop one element after the other from element 0. An array filled by a loop may not be read back yet. Not together with `or null`, not in `requires`, and not with `assumes`. A caller may hand over a local array of fixed length in which nothing is written yet. What stood there before the call is unknown: a statement that uses it can't be proved. |
| `@ x0`, `@ l.buf` | the address is in this register, or in this field |
| `or null` behind the place of a struct | the pointer may be NULL. The model gets `none` or `some …`. An array behind it then has no elements, `[]`; its length must stand in a field of the same struct |
| `length l.cap`, `length 2 * l.cap`, `length n`, `length 16` | a field, an argument of 32 or 64 bits, a multiple of one of them, a fixed number. With I32 or I64 a negative number means no elements |
| `position l.next in d` at the end | this field points to an element of `d`, or right behind the last one. In the model it is the number of the element |
| `returns void`, `returns U32 @ x0` | the function gives nothing back, or a number of this type in x0. The register belongs to it |
| `signed` behind `returns …`, and behind `stack …` and `calls …` if you have them | the function signs its return address, or it calls one that does, see [Signed return addresses and any load address](#signed-return-addresses-and-any-load-address) |
| `anywhere` behind that | Linux may load the file at any address |
| `requires m.l.cap ≠ 0#32` at the very end | one more condition on the call, in the words of the model |
| `(self : U64 @ x0)` beside `(l : … @ x0)` | the address itself as a number, if the function stores it or gives it back |

In `requires` you may use only `m` with its parts (`m.l.cap`, `m.d.length`), a number that is an argument, by its name (`0 ≤ n.toInt` for `(n : I32 @ x2)`), `toNat` and `toInt`, for an argument with
`or null` also `isSome` and `isNone`, numbers such as `5`, `0x10` and `0#32`, `∀` and `∃` with a type or a bound
(`∀ i < m.l.cap, …`), the signs `∧ ∨ ¬ → ↔ = ≠ < > ≤ ≥ + - * / %` and round brackets. Conditions on single
elements of an array are not possible here. Write a power as a number: `4294967296`, not `2 ^ 32`. Anything else is
refused, and the message says why.

**A number has the width of the field that you compare it with.** For a U32 field `4294967296` is 0, so
`m.l.cap < 4294967296` is never true, and Lean does not warn you. For such numbers, and to compare a field with a
length, write `.toNat`.

**`<`, `≤`, `>` and `≥` compare without a sign, for an I32 field or argument, too.** `m.l.level < 10` leaves out all negative numbers, and `m.l.level > 0` lets them in. For an argument `(n : I32 @ x2)`, `0 ≤ n` is always true. The command does not warn you. For a number with a sign write `m.l.level.toInt < 10` and `0 ≤ n.toInt`.

| You want to say | Write |
|---|---|
| the field is an even number | `requires m.l.cap % 2 = 0` |
| a limit that does not fit into the field | `requires m.l.cap.toNat < 4294967296` |
| `d` has at least as many elements as the field says | `requires m.l.cap.toNat ≤ m.d.length` |
| `c`, declared as `(c : rwStruct Count @ l.full or null)`, is not NULL | `requires m.c.isSome`. You can't name its fields here |

List every field of a struct, with its offset. Bytes that no field names stay as they are, and the theorem says so.

**Types:** `U8`, `U16`, `U32`, `U64`, and with a sign `I8`, `I16`, `I32`, `I64`. In Lean both kinds are `BitVec` of that width. The size of a struct is a multiple of its `align`, and the offset of a field a multiple of the field's size.

**Some names are taken,** because `Memory.lean` uses them itself. For arguments these are above all `s`, `p`, `i`, `k`, `m`, `E`, `V`, `now`, `call`, `data`, `given` and `out`; for structs `Ctx`, `Block`, `Part`, `State`, `Call`, `List` and `String`. The command says so. Choose another name: it does not matter for the claim.

**2. Run the commands**, after `listing`. The loop of this function begins at instruction 4:

```
python3 -B -m tools.open_door.paths  --elf F --function log_add --cut 4 --out DIR
python3 -B -m tools.open_door.memory --elf F --function log_add --cut 4 --memory log_add.mem --out DIR
```

Now read section 1 and 6 of `DIR/OpenDoor/log_add/Memory.lean`: `Mem` is what your model gets, `After` or `Mem` is what it gives, and each `wayK` is one way through the code. For example:

```lean
theorem way2 (c : Ctx plan E s m0) …
    (in4 : x0 < m.d.length)
    (le8b : x3 ≤ m.d.length)
    (when8 : x0 + 1 ≠ x3)
    (next : From4 plan E s m0 r { m with d := (m.d.set x0 ((m.d[x0]) + x1)) } (x0 + 1) x1 x3) :
    From4 plan E s m0 r m x0 x1 x3
```

Read it backwards: to show that a call at instruction 4 ends as `r` says, show that `x0` is an index, that the branch goes this way, and that the call one round later ends so. `x0` and `x3` are addresses in the registers. Here they are the numbers of the elements.

A premise `in…` says which element the code touches there, and that it is one of the array. Two forms look unusual:

- `(in12 : 1 ≤ k ∧ k - 1 < m.d.length)`: the element in front of element `k`, as in `d[k-1]`. The first half counts: in Lean `0 - 1` is 0, but the code would read in front of the array.
- `(in12 : 8 ∣ x0.toNat ∧ x0.toNat / 8 < m.d.length)`: the counter counts bytes, not elements of 8 bytes. Say in your invariant that it is 8 times the number of the element. The premise `8 ∣ …` is needed because `/` rounds down in Lean.

A pointer that walks down may end one element in front of the array. `memory` allows that as long as nothing is read or written there. In an `outArray` or a table of the program file it refuses places in front of the address in the register, and counters in bytes.

**3. Write `Proof.lean`:** the model, and `prove` with one `wayK` for each way. The command prints the statement. Write it out, `check` wants to see the code in it.

```lean
import OpenDoor.log_add.Memory
noncomputable section
namespace OpenDoor.log_add
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

def model (m : Mem) (v : BitVec 64) : After := { d := m.d.map (· + v) }

/-- What the function still has to do from element i on. -/
def fromOn (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) : List (BitVec 64) := xs.take i ++ (xs.drop i).map (· + v)
theorem fromOn_last (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (h : i < xs.length) (last : i + 1 = xs.length) :
    fromOn v i xs = xs.set i (xs[i] + v) := by
  unfold fromOn; apply List.ext_getElem <;> grind
theorem fromOn_step (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (h : i < xs.length) :
    fromOn v i xs = fromOn v (i + 1) (xs.set i (xs[i] + v)) := by
  unfold fromOn; apply List.ext_getElem <;> grind

/-- The loop: n rounds are left after this one. -/
theorem loop {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) (v : BitVec 64) :
    ∀ (n i : Nat) (m : Mem), m.l = m0.l → i + 1 + n = m.d.length → From4 plan E s m0 { d := fromOn v i m.d } m i v m.d.length
  | 0, i, m, same, left => way3 c (by omega) (by omega) (by omega) (by rw [fromOn_last v i m.d (by omega) (by omega)]) same
  | n + 1, i, m, same, left => way2 c (by omega) (by omega) (by omega) (by
      have next := loop c v n (i + 1) { m with d := m.d.set i (m.d[i] + v) } same (by simp; omega)
      rw [fromOn_step v i m.d (by omega)]
      simpa using next)

theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c v => by
  have count := c.call.d_count
  by_cases none_ : m0.l.cap = 0#32
  · exact way0 c none_ (by simp [model, List.eq_nil_of_length_eq_zero (count.trans (by rw [none_]; rfl))])
  · have some_ : m0.l.cap.toNat ≠ 0 := fun h => none_ (BitVec.eq_of_toNat_eq h)
    have go := loop c v (m0.d.length - 1) 0 m0 rfl (by omega)
    rw [count] at go
    exact way1 c none_ (by simpa [fromOn, model] using go)
end OpenDoor.log_add
```

**4. The example call** is written for you, and Lean checks it: the areas lie one behind the other, a length is 3, a position is 1. It also has the theorem `can_hold`, which `check` asks for. Choose other numbers with `--value`:

```
python3 -B -m tools.open_door.memory --elf F --function log_add --memory log_add.mem --out DIR --example --value l.cap=5
```

If these numbers do not meet your `requires`, Lean refuses `Example.lean`. Then choose others with `--value`.

**5.** `check` as in [chapter 11](README.md#11-the-last-step-and-what-to-tell-the-person). It writes `Memory.lean` again from your description and compares. So don't edit that file: change the description and run `memory` again.

**With `--callee`** the caller and the called functions can each have a `Memory.lean`. A finished example is [examples/reset_count](examples/reset_count), which calls [zero_count](examples/zero_count). **A struct that the caller hands over needs the same `struct` line in both descriptions. So name in both all fields that one of the two functions uses.** In the description of the caller write `stack 32 calls zero_count` behind the result: in the same line, or in the next one with spaces in front. The number is all bytes below the stack pointer that the function and everything it calls use, a multiple of 16. The function may also keep values on its stack beside the call: numbers of 8, 16, 32 or 64 bits, addresses, places in an array. `Memory.lean` calls them `own1`, `own2` and so on, and you write nothing for them in the description. This also fits in a function without a call: then write `stack 16` alone, with your number. Several functions: `calls clear, first`. If a called function calls others itself, name those behind `calls`, too. A called function that takes and returns only numbers needs this file, too. Its description names no struct and no array: `memory (a : U32 @ x0) (b : U32 @ x1) returns U32 @ x0`. Run `paths` and `memory` for the called functions first, then for the caller; give `paths` and `check` one `--callee NAME` for each called function. For each call `memory` writes a theorem, for example `call4` for the `BL` at instruction 4. In your proof you give it the `result` of the called function, `call4 c OpenDoor.zero_count.result (...)`, and what follows the call stands in the brackets. If the called function gets an array whose length stands in a register, the proof of its length comes first: `call6 c OpenDoor.clear.result c.a_count.symm (...)`. If the array stands behind a field of a struct, write what follows as `(next := ...)`. The theorem in `Memory.lean` shows what it wants. The called function may also be the last step, as in `return first(x);`, where the compiler writes a plain jump. For the jump at instruction 5 `memory` writes `jump5`, and nothing follows it: `jump5 c OpenDoor.first.result rfl`. The `rfl` proves that your model gives what the called function gives; if Lean refuses it, prove this step, for example with `(by simp [model, h])`. If your function makes no other call and neither of the two uses the stack, write `stack 0 calls first`. If the result of the called function is wider than yours, it is cut; a narrower one is refused. Such a jump into an assumed function is refused, too.

`memory` can't use a called function that has a name of your own (`from`, chapter 1 of the [handbook](README.md)) yet: then write the proof of the caller by hand, as in [copy4_ok](examples/copy4_ok). It refuses a called function that gets a part of an array, the same struct or array twice, an array with another element size than in the caller, or a struct with a field that holds a position. It refuses a called function whose own description has a struct behind another struct (`@ l.full`); the caller may have one and hand it over. It also refuses a called function whose description has `requires` or `assumes`, a function that ends with a jump into another one and reaches one that calls others itself, a called function that reads a table (`constants`) and gets a struct or an array on the caller's own stack, a caller that needs a value which it kept in x0 to x17 over the call, and one that reads through a returned pointer. In all these cases write the proof by hand, as in [examples/copy4_ok](examples/copy4_ok). A function whose description has `stack` can't have a field with `position` yet: `memory` refuses it.

A caller may hand a struct or an array on its own stack to a called function, also together with arrays that it got itself. Such a local array needs a fixed length. Before the call every field and every element must be written, except if the called function describes the struct as `outStruct` or the array as `outArray`. Two local areas in one call must lie apart, unless the called function only reads both.

If `check` says `is declared twice` and names two `Memory.lean` files, Lean has written the same helper theorem of the library into two of these files. That is a limit of the check, also if all proofs are right. The library holds the helper theorems of all descriptions that we have tried, so you should not meet it. If you do, only one function can keep its description. If one of them stores a position, take that one: a statement by hand counts positions modulo 2^64 only, and `check` doesn't ask for more there. If more than one of them stores a position, say in your answer that for the others the position is only known modulo 2^64. For each other function write the statement and the proof by hand, without `Memory.lean`.

## Signed return addresses and any load address

Most functions of Ubuntu packages sign their return address (`paciasp` at the start, `autiasp` before the return), and Linux loads most programs and libraries at any address. Say both in the last line of the description:

```
memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0
  stack 48 calls restart signed anywhere
```

- **`signed`** if the function has `paciasp`, or calls a function that has it. The statement is then `WorksSigned`.
- **`anywhere`** if the program file is of type DYN. The statement then begins with `Claim.Anywhere`. All called functions stand in the same file, and their descriptions say `anywhere`, too.

If a word is missing, or stands there without need, the command says so. A `requires` comes behind both. In your proof nothing changes: neither the ways nor the model mention the signing or the load address. Give each called function to `paths` and `check` with `--callee`. Read [any-address.md](any-address.md) too, and name in your letter [the two conditions](../MATRIX.md#branch-protection) that signing adds.

**Refused for now:**
- with either word: `assumes`, `constants`, a field with `position` that the function may write, and a called function that calls others itself or reads a table,
- with `signed`: `outStruct`, `outArray` and `or null`, also in a called function; an array whose length is an argument of 32 bits, an argument or a field with a sign, or a multiple of an argument; a value of less than 64 bits on the function's own stack; and a loop in a function that signs but has no stack of its own. Give an argument that is a length as `U64`, if the function reads all 64 bits.

## A table of the program file

If the function reads a constant table, name it at the end of the description, behind `returns` and `stack`:

```
struct Meter size 8 align 4 [kind : U32 @ 0, total : U32 @ 4]
memory (box : rwStruct Meter @ x0) (n : U32 @ x1) returns U32 @ x0 constants price : U16 length 4
```

`price` is the name of the table in the program file, and in your model `price i` is entry i. Put commas between several tables. If you want another name, write `sizes = CSWTCH.5 : U32 length 10`; if the table has none, its address: `sizes = 0x10000200 : U32 length 10`. `memory` needs `--elf` here. Your theorem in `Proof.lean` is called `works`; `Example.lean` then holds `result`. Give `check` the table, too, with its name in the program file: `--constant price`, `--constant CSWTCH.5`. If it has none, give address and number of bytes: `--constant sizes=0x10000200:40`. For several tables repeat the option, in the order of the description.

`check` compares the bytes with the program file. That they still stand there when the function is called is an assumption, see [program-data.md](program-data.md).

**If the function calls others,** name in its description every table that it or a called function reads, each once, also a table that only a called function reads: `… stack 32 calls price_of constants price : U16 length 4`. The order may differ from that in the called function. `check` needs all tables and all called functions: `--callee price_of --constant price`.

`memory` refuses `constants` together with `assumes` or `position`, and in a file that Linux loads at any address. If the function itself jumps to another one at its end, neither it nor a function behind `calls` may have `constants`. It also refuses two tables that share bytes, a table whose address is no multiple of the entry size, entries that the code reads with another size, two at once (`ldp`) or with a sign (`ldrsw`, `ldrsh`, `ldrsb`), and a table whose address is a value or stands in a comparison. All tables together may have at most 16,384 bytes.

## What helps in the proof

| You need | You write |
|---|---|
| the length of `d` as a field | `c.call.d_count` |
| a position is not behind the end | `c.call.l_next_in`, for `position l.next in d` |
| your `requires` | `c.call.required` |
| a pointer that may be NULL | `cases h : m0.c with`, and hand `h` to the way |
| a branch | `by_cases`, with the text of `whenK` |

- **Write constants as `1#32`, not `1`,** in the model and in `by_cases`. They mean the same, but `rw` does not see that.
- To show `result : r = …`, begin with `rw [model, ite_eq_left h]` or `ite_eq_right`. If two sides then only look alike, add `rfl`.
- After `List.set`, `simp` knows the new length: `List.length_set`.

## Two traps in the model

- **`List.set` past the end does nothing, without a word**, and `m.d[i]?.getD 0` gives 0 there. The ways ask you whether the *function* stays inside. For each index in the *model's own* text ask yourself whether it is `< length`, and say in the letter what happens if not.
- **If the function stores a position,** `Memory.lean` has a second statement, `Within`. The claim alone counts positions modulo 2^64, so it would also accept one that is 2^61 elements too far. Prove `theorem position : Within model := within fun call => …` beside `result`. `check` refuses the proof without it. Write both for the same model, and the printed statement as it is: `check` refuses any other one here. One more condition on the call goes into the description, with `requires`.

## What to tell the person, besides chapter 11

1. **All areas lie apart,** if one of them is written: the structs, the arrays and the counter that a field points to. A pointer from one area into another, or into the struct itself, is not covered, except for a `position`.
2. **NULL:** without `or null` the pointer must not be NULL, also where the function does not look at it.
3. **Which area.** The one that the field pointed to **when the function was called**. Positions count from the start of the array at the call, also those afterwards.
4. **What stays:** everything that is only read, the bytes between the fields, and all other memory that the program can read.
5. **A length with a sign** (`int n`) is `I32`. If `n` is negative, the array has no elements. In the model the length is then `n.toInt.toNat`. Of an `I32` or a `U32` in a register only the lower half counts, and the caller may leave anything in the upper half. Look at what the function does with a negative number.
6. Each `requires`, in plain words. It is a condition on the caller, not something that you have shown.
