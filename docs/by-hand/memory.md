# Functions that read or write memory: describe it once

For structs, arrays, pointers that stand in a struct, and pointers into an array. You describe the memory in a few lines. The command `memory` writes the statement for your model and proves every load and store for it. **In your proof you see values and questions such as `i < length`, no addresses.**

It does not fit yet: a value on the function's own stack that is read with another size than it was written, or with an index register, a local variable whose address is stored in memory or returned, values on its own stack together with an assumed function, a load that keeps the sign from the function's own stack or from a table in the program file, a load or store with an index register and `sxtx`, an index register of 32 bits that counts bytes into an array, an array whose length is only the distance of two pointers, a list that ends at a mark other than zero, a writable list that ends at zero, a load with an index register across struct fields that differ in width, are more than 16 or are read with their sign, a store with an index register across struct fields, an array whose length stands in memory with the high byte first (big-endian; `Works` has no form for that either), a list of structs, calls of functions outside your program. The command refuses these and names the instruction. Then use [followed-pointer.md](followed-pointer.md).

**Parts of a field and several values at once.** A load can read part of a field, several neighbouring fields or several array elements at a fixed distance (except with `until`). The first byte goes at the low end. A store into part of a field keeps the other bytes (`replaceBytes` counts from byte 0). A store over several fields gives each its part of the number. No byte may fall in a gap. If the address need not be a multiple of the size, give `listing`, `paths` and `memory` the same `--any-address N`, also with `--example`, where N is the number of the load. For example, do this for `ldr w0, [x0]` on four bytes of a `U8` array. The example then shows a run. The `Certified` record asks for alignment here. The option takes only the loads in [Loads at any address](README.md#loads-at-any-address). A store of 8 bytes in a struct with `align 4` is refused.

**Two values and a moving pointer.** A load of two values (`ldp`) may also move its pointer, before or after the load, forwards or backwards, and by another distance than the width of the pair. Both values have 32 or 64 bits and stand in an array or a struct.

**An index into neighbouring fields.** If 2 to 16 neighbouring fields of a struct have the same width, an unsigned load may pick one of them with an index register. These must be all fields from the first one that can be picked to the end of the struct, without a gap; if a field of another width stands behind them, the command refuses the load. The result is `getD` on the list of these fields; the lemma `fields_get` turns it into the field itself. The way asks you to show that the index is in range and, if the register counts bytes, that it is a multiple of the field's size.

**An array inside a struct.** Write `slot : U64 @ 8 count 16` for sixteen 8-byte numbers starting at byte 8. The next field can start at byte 136. In the model `m.q.slot` is a list and `m.q.slot_count` proves its length. When you change `slot` with `List.set`, give `slot_count := by simp [m.q.slot_count]` too. The way asks you to show that the index is less than 16. Use a name like `idx` for a number in a register. The command already uses `i`. This form takes one whole element at an index, with no calls, stack, output areas, nullable pointers or `position`. A struct inside another struct or inside an array is still refused.

**Vector registers.** If the function only copies or clears structs through them, the command writes the proof as for every other function, with the statement `WorksVector` in place of `Works`, and says so. It refuses the rest and names the instruction. Without `--elf` it still writes the statement and the rules for the memory; then write `WorksVector` in place of `Works` in `Proof.lean` yourself, and prove the ways by hand. If a field has `position`, `check` refuses this for now. Both are in [vector-registers.md](vector-registers.md).

## The steps

The example is this function. Lean has checked its proof, and `check` ends with `CHECKED, NOT A PASS`: the result is a Lean theorem, not a pass of the tool. All its files, with the letter: [examples/log_add](examples/log_add). The program is [log.c](examples/log.c); its first lines say how to compile it.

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
| `endAt x1` | in place of a length: x1 holds the address right behind the last element, as in `f(p, end)`. See "A loop that walks with a pointer" |
| `position l.next in d` at the end | this field points to an element of `d`, or right behind the last one. In the model it is the number of the element |
| `returns void`, `returns U32 @ x0` | the function gives nothing back, or a number of this type in x0. The register belongs to it |
| `signed` behind `returns …`, and behind `stack …` and `calls …` if you have them | the function signs its return address, or it calls one that does, see [Signed return addresses and any load address](#signed-return-addresses-and-any-load-address) |
| `anywhere` behind that | Linux may load the file at any address |
| `requires m.l.cap ≠ 0#32` at the very end | one more condition on the call, in the words of the model |
| `(self : U64 @ x0)` beside `(l : … @ x0)` | the address itself as a number, if the function stores it or gives it back |

**The length is none of these,** for example a start plus a count? Use [the joint claim](joint-claim.md) with `.given` as the length, as in the example [swap_at](examples/swap_at). The statement then holds for an array of any length, and you say in `allowed` which elements must exist. This works for arrays that the function reads or changes, not for an `outArray`. Don't leave out calls that were asked for only because their length can't be written here.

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

**Long code without a branch.** If more than 150 instructions follow each other without a branch, a call or a cut, both commands set cuts of their own, about every 100 instructions, and print them. Lean then needs less time. Such a cut asks for no condition from you: apply the ways one inside the other. For three of them the proof of a function without a loop is `prove fun c => way0 c (way1 c (way2 c rfl))`. `--only-my-cuts` turns this off. Give it to both commands or to none.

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

**A long value has a name.** If the code computes a value of 60 characters or more and uses it more than once, the way names it:

```lean
    (when21 :
      let v9 : BitVec 64 := ((x0 + (m.d[x3])) ^^^ ((x0 + (m.d[x3])) >>> (3 : Nat))) + 17#64
      v9 &&& 2#64 = 0#64)
```

Give this value a definition of your own with the same text, `def pre (a : BitVec 64) : BitVec 64 := (a ^^^ (a >>> (3 : Nat))) + 17#64`, and use it in the model. Then `h : pre (x0 + m.d[x3]) &&& 2#64 = 0#64` fits as it is. For `next` and `result` write `refine wayK … ?_` and then `show` with `pre (x0 + m.d[x3])` in place of the name. To see the names, write `intro v9`.

A pointer that walks down may end one element in front of the array. `memory` allows that as long as nothing is read or written there. In an `outArray` or a table of the program file it refuses places in front of the address in the register, and counters in bytes.

**3. Write `Proof.lean`:** the model, and `prove` with one `wayK` for each way. The command prints the statement. Write it out, `check` wants to see the code in it.

```lean
module
public import OpenDoor.log_add.Memory
@[expose] public noncomputable section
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

With `--example` the command writes only `Example.lean`. `Memory.lean` comes from the first run, without `--example`.

If these numbers do not meet your `requires`, Lean refuses `Example.lean`. Then choose others with `--value`.

**5.** `check` as in [chapter 11](README.md#11-the-last-step-and-what-to-tell-the-person). It writes `Memory.lean` again from your description and compares. So don't edit that file: change the description and run `memory` again.

**A call that never happens,** for example a panic that your `requires` excludes: give `--never NAME` to `memory --elf`, as to `paths` and `check`. The ways to that call are left out. The claim stays the same, so your proof must show at the branch before it that no permitted input goes there.

**With `--callee`** the caller and the called functions can each have a `Memory.lean`. A finished example is [examples/reset_count](examples/reset_count), which calls [zero_count](examples/zero_count). **A struct that the caller hands over needs the same `struct` line in both descriptions. So name in both all fields that one of the two functions uses.** In the description of the caller write `stack 32 calls zero_count` behind the result: in the same line, or in the next one with spaces in front. The number is all bytes below the stack pointer that the function and everything it calls use, a multiple of 16. The function may also keep values on its stack beside the call: numbers of 8, 16, 32 or 64 bits, addresses, places in an array. `Memory.lean` calls them `own1`, `own2` and so on, and you write nothing for them in the description. This also fits in a function without a call: then write `stack 16` alone, with your number. Several functions: `calls clear, first`. If a called function calls others itself, name those behind `calls`, too. A called function that takes and returns only numbers needs this file, too. Its description names no struct and no array: `memory (a : U32 @ x0) (b : U32 @ x1) returns U32 @ x0`. Run `paths` and `memory` for the called functions first, then for the caller; give `paths` and `check` one `--callee NAME` for each called function. For each call `memory` writes a theorem, for example `call4` for the `BL` at instruction 4. In your proof you give it the `result` of the called function, `call4 c OpenDoor.zero_count.result (...)`, and what follows the call stands in the brackets. If the called function gets an array whose length stands in a register, the proof of its length comes first: `call6 c OpenDoor.clear.result c.a_count.symm (...)`. If the array stands behind a field of a struct, write what follows as `(next := ...)`. The theorem in `Memory.lean` shows what it wants. The called function may also be the last step, as in `return first(x);`, where the compiler writes a plain jump. For the jump at instruction 5 `memory` writes `jump5`, and nothing follows it: `jump5 c OpenDoor.first.result rfl`. The `rfl` proves that your model gives what the called function gives; if Lean refuses it, prove this step, for example with `(by simp [model, h])`. If your function makes no other call and neither of the two uses the stack, write `stack 0 calls first`. If the result of the called function is wider than yours, it is cut; a narrower one is refused. Such a jump into an assumed function is refused, too.

For a called function with a name of your own, write that name behind `calls` and give the whole choice with `--callee` as in chapter 1 of the [handbook](README.md). `memory` refuses a called function that gets a part of an array, the same struct or array twice, an array with another element size than in the caller, or a struct with a field that holds a position. It refuses a called function whose own description has a struct behind another struct (`@ l.full`); the caller may have one and hand it over. It also refuses a called function whose description has `requires` or `assumes`, a function that ends with a jump into another one and reaches one that calls others itself, a called function that reads a table (`constants`) and gets a struct or an array on the caller's own stack, a caller that needs a value which it kept in x0 to x17 over the call, and one that reads through a returned pointer. In all these cases write the proof by hand, as in [examples/copy4_ok](examples/copy4_ok). A function whose description has `stack` can't have a field with `position` yet: `memory` refuses it.

A caller may hand a struct or an array on its own stack to a called function, also together with arrays that it got itself. Such a local array needs a fixed length. Before the call every field and every element must be written, except if the called function describes the struct as `outStruct` or the array as `outArray`. Two local areas in one call must lie apart, unless the called function only reads both.

## Arguments that the caller leaves on the stack

If the first eight integers come in x0 to x7, the caller can leave the ninth at `sp` and the tenth eight bytes further on. Put these arguments in one `roStruct` at the stack pointer **as it was at the call**. For a function that returns the ninth argument you can write

    struct Slots size 16 align 16 [ninth : U32 @ 0]
    memory (args : roStruct Slots @ sp) returns U32 @ x0

In the model write `m.args.ninth`. It takes four bytes. The caller may leave anything in the other four bytes of that place. For a tenth argument of eight bytes add `, tenth : U64 @ 8` before `]`. Offsets are 0, 8, 16 and so on. Give the area `align 16` and round its size up to a multiple of 16. All those bytes must be readable and lie apart from every area the function writes.

If the function takes 16 bytes for itself, write `stack 16` behind the result as usual. These bytes lie below the arguments. The tenth argument is now at `[sp, #24]`. Keep `@ 8` in the description.

Use this for direct loads at fixed offsets from `sp`, of the size you wrote. With `--elf`, `memory` refuses stores into the caller's places, loads that also move `sp` there and loads that take padding with the value. Leave out `or null`, `calls` and `assumes`. Write `Example.lean` by hand here. `--example` cannot yet put a struct at `sp`.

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
- with either word: `assumes`, a field with `position` that the function may write, and a called function that calls others itself or reads a table,
- with `signed`: `constants`, `outStruct`, `outArray` and `or null`, also in a called function; an array whose length is an argument of 32 bits, an argument or a field with a sign, or a multiple of an argument; a value of less than 64 bits on the function's own stack; and a loop in a function that signs but has no stack of its own. Give an argument that is a length as `U64`, if the function reads all 64 bits.

## A table of the program file

If the function reads a constant table, name it at the end of the description, behind `returns` and `stack`:

```
struct Meter size 8 align 4 [kind : U32 @ 0, total : U32 @ 4]
memory (box : rwStruct Meter @ x0) (n : U32 @ x1) returns U32 @ x0 constants price : U16 length 4
```

`price` is the name of the table in the program file, and in your model `price i` is entry i. Put commas between several tables. If you want another name, write `sizes = CSWTCH.5 : U32 length 10`; if the table has none, its address: `sizes = 0x10000200 : U32 length 10`. `memory` needs `--elf` here. Your theorem in `Proof.lean` is called `works`; `Example.lean` then holds `result`. Give `check` the table, too, with its name in the program file: `--constant price`, `--constant CSWTCH.5`. If it has none, give address and number of bytes: `--constant sizes=0x10000200:40`. For several tables repeat the option, in the order of the description.

`check` compares the bytes with the program file. That they still stand there when the function is called is an assumption, see [program-data.md](program-data.md).

**If the function calls others,** name in its description every table that it or a called function reads, each once, also a table that only a called function reads: `… stack 32 calls price_of constants price : U16 length 4`. The order may differ from that in the called function. `check` needs all tables and all called functions: `--callee price_of --constant price`.

`memory` refuses `constants` together with `assumes` or `position`. If the function itself jumps to another one at its end, neither it nor a function behind `calls` may have `constants`. It also refuses two tables that share bytes, a table whose address is no multiple of the entry size, entries that the code reads with another size, two at once (`ldp`) or with a sign (`ldrsw`, `ldrsh`, `ldrsb`), and a table whose address is a value or stands in a comparison. gcc often reaches two `static` tables of one source file through one address. `memory` reads that, except for a table of bytes that lies behind a table with wider entries: then it says that the memory line names nothing at this address. If you compile the file yourself, `-fno-section-anchors` gives each table its own address. All tables together may have at most 16,384 bytes.

**In a file that Linux loads at any address** write `anywhere` behind the tables, once: `memory (x : U32 @ x0) returns U32 @ x0 constants hextab : U8 length 16 anywhere`. Give `listing`, `paths` and `check` each table with `--constant`. There `memory` also refuses `signed`, `calls`, `variables`, vector registers and `--any-address` together with a table.

**An index with a mask.** For `table[x & 15]` a way asks for `(x &&& 15#64).toNat < 16`. `masked_lt x _ 4 rfl` proves it; 4 says how many bits of the mask are 1. If the way shows the value in a wider register, take `maskedWidth_lt`. These theorems turn such an index into ordinary arithmetic: `masked` (`% 2^k`), `shifted` (`/ 2^s % 2^k`), `rotLow` (the same behind a rotation, if the field lies in one piece) and `lowInput` (an argument of 32 bits in a register of 64). They stand in `CertiFFI.Card.Entry.CallSafety.Lift`, module `CertiFFI.Card.Entry.CallSafety.MemoryMasks`. `Memory.lean` imports the module if the function reads a table at any address through a mask; otherwise import it in `Proof.lean`.

## Variables of the program

If the function reads or changes global or `static` variables of the program, name them at the end of the description, behind `returns`, `stack` and `constants` and in front of `requires`. So far this works only for programs with fixed addresses, linked with `-static -no-pie`, that still have their symbol table, and not for a function that signs its return address.

```
memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U32
```

Write `rw` if the function may change the variable, `ro` if it only reads it. The name is the one in the program file. If you want another name, or the file has the name twice, write `rw n = count.0 : U64` or `rw n = count@0x1988 : U64`. The type is `U8` to `U64`, `I8` to `I64`, the name of a `struct` line, or a number type with `length 8`. The function needs no arguments: `memory returns U64 @ x0 variables ro count : U64`.

In your model each variable is a field of `Mem`: `m.count`, and `m.table` for an array, a list. `memory` needs `--elf` here. Your theorem in `Proof.lean` is called `works`; `Example.lean` then holds `result`. Give `check` every variable, in the order of the description: `--variable count --variable last`, or with its address: `--variable count=0x1988`. `check` compares address and size with the program file.

**Example.** `tick` adds 1 to `count`, stores `x` in `last` and returns the new `count`. This is the model:

```lean
def model (m : Mem) (x : BitVec 32) : BitVec 64 × Mem :=
  (m.count + 1#64, { count := m.count + 1#64, last := x })
```

`Memory.lean` holds the text of the statement for it. The proof is `prove fun c _ => way0 c rfl`.

**Your model must give each array variable a list of the right length.** If the list is too short, the missing elements count as 0; if it is too long, the rest is dropped. `List.set` keeps the length. With `prove`, Lean accepts no other length.

`memory` refuses `variables` together with `calls`, `assumes` or `position`, and in a file that Linux loads at any address. `check` refuses them in a function that signs its return address. `memory` also refuses a type whose size is not that in the program file, `rw` for a variable in read-only memory, a store into an `ro` variable, variables that overlap, thread-local variables such as `errno`, a symbol without a size, a program without a symbol table (`strip`), a variable in the loader's table (the GOT), and a load or store that is not one field of the struct or one element of the array.

**Tell the person what the statement does not say:**

- **Nobody else changes the variables during the call.** That is an assumption about other threads, signal handlers and devices. `count += 1` is not one step: if two threads do it, one of the two can get lost.
- **Interrupted runs** are not covered.
- **What a variable contains at the start of the program** is not in the statement. It holds for any content at the call. If the function needs a certain content, that is a `requires`. The statement then says nothing about calls with another content, and you must say so.
- **Pointers into the variables.** A call is not covered if an argument points into a variable that the function may change, or if memory that the function may change, by an argument or on its stack, overlaps one of the variables.
- **A pointer that stands in a variable** (`head->next`) is only a number here. What it points to is not covered, and can't be described yet.

**An array that ends at zero.** Write `(d : roArray U8 @ x0 until 0)` for a list that includes its first zero. `U16`, `U32` and `U64` work too. For at most `n` elements write `(d : roArray U8 @ x0 until 0 max n) (n : U64 @ x1)`. The limit counts all 64 bits. If it comes first, `m.d` has `n` elements and no zero. It is empty for `n = 0`. The caller must supply the list up to and including its zero (with `max`: up to the zero or `n` elements, whatever comes first). What stands behind it need not be readable, and a function that reads there can't be proved. The example call has the zero as its third element; with `--value n=3` or `n=2` it shows the end by the limit. Use `c.call.d_first` for the first load and `c.call.d_next hi nz` for the next, where `hi` says `i < m.d.length` and `nz` says `m.d[i] ≠ 0`. With `max` use `prove_at` and give one more proof in each case, `0 < s.regs.gpr[1].toNat` or `i + 1 < s.regs.gpr[1].toNat`. `c.call.d_bound` bounds the length by the limit. `c.call.d_last hi z` says a zero is last, `c.call.d_before` says each earlier element is nonzero and `c.call.d_ends` gives `EndsAt` itself. Use a register for the address and read one element at a time. Leave out `or null`, calls, tables, variables, stack arguments, `stack` and vector registers.

## A loop that walks with a pointer

`while (p < end) sum += *p++;` gets an end pointer in place of a length:

```
memory (d : roArray U64 @ x0 endAt x1) returns U64 @ x0
```

**What the claim then says:** x1 is the address of `d` plus 8 times the number of its elements, and `d` ends at or below 2^55. So the
statement says nothing about a call where the end lies in front of the start, or not a whole number of elements behind it. If both
addresses are equal, `m.d` is `[]`, and that call is covered. Say this to the person. `check` prints it, too.

**In the ways** a register that walks through `d` is the number of an element: `From4 … x0 x2` says that x2 holds the address of element
`x2` of `d`. The end pointer has no name, because it is always `m0.d.length`. `p < end` becomes `x2 < m.d.length`. If the code moves
the end pointer itself (`*--end`), it becomes such a number, too, and begins with `m0.d.length`.

**The proof** goes by induction on the rounds that are left. This is all of it for the sum, with the loop cut at instruction 4:

```lean
def model (m : Mem) : BitVec 64 := m.d.foldl (· + ·) 0#64

theorem loop (c : Ctx plan E s m0) (k : Nat) : ∀ (i : Nat) (sum : BitVec 64), i + k + 1 = m0.d.length →
    From4 plan E s m0 ((m0.d.drop i).foldl (· + ·) sum) m0 sum i := by
  induction k with
  | zero =>
    intro i sum last
    refine way3 c (by omega) (by omega) ?_
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k more =>
    intro i sum rest
    refine way2 c (by omega) (by omega) ?_
    rw [List.drop_eq_getElem_cons (by omega)]
    exact more (i + 1) _ (by omega)
```

In `result`, use `by_cases empty : m0.d.length ≤ 0` for the test in front of the loop, and `loop c (m0.d.length - 1) 0 _` for the rest.
For a loop that writes, let `loop` speak of a list `done ++ todo`, and for one that goes down, of `m0.d.take (i + 1)`.

If a way asks for `inK : m0.d.length < m.d.length`, the code reads behind the end. No proof can give you that.

**Not supported:** an `outArray` with `endAt`, two arrays that end at one register, `variables` together with `endAt`, a call of a
function that has an `endAt` itself, and a pointer into the array as the result.

## Two indexes and an array of pointers

For `a[row * width + col]`, give the length of the whole array in elements. Write one `requires` at the end. Put spaces at the start of each continuation line. Join conditions with `∧`.

    memory (a : roArray U64 @ x0 length n) (n : U64 @ x1)
      (width : U64 @ x2) (row : U64 @ x3) (col : U64 @ x4) returns U64 @ x0
      requires col.toNat < width.toNat ∧ row.toNat * width.toNat + col.toNat < n.toNat

The first test keeps the column in its row. The last test bounds the element. Put `toNat` on each number before multiplying. A test after the machine multiplication could accept a product that wrapped. For a straight `madd` and scaled word load as above, `read0` proves the bound and that the index did not wrap. Keep the product and sum in that order in the last test. If the condition is written in another way, there is no `read0`, and `way0` asks you for the bound of the machine's own number. For the model `m.a[row.toNat * width.toNat + col.toNat]?.getD 0` use `prove_at fun c => read0 c rfl`. The default 0 is never used. This rule covers a single way with a 64-bit result and length, without a stack or calls.

For a byte table in the program file use the total size, for example `constants jumps : U8 length 1024` for four rows of 256 bytes. The ways recognise `add` with `uxtb` for the column and `ldrb` with the row offset. With `ubfiz` shifting the low two bits of the row left by eight, the bound follows from the instructions.

For `tab[idx]->value` describe the table as `(tab : roArray U64 @ x0 length 3)`, the index as `(idx : U64 @ x1)` and the target as `(cell : roStruct Cell @ tab[idx])`. Give the `struct Cell` line as usual. End with `requires` and the bound `idx.toNat < 3`. Use `or null` after `tab[idx]` if the function also works for a null entry. Then `m.cell` is an option. The table must be readable. Only the selected entry needs a target. The two read areas may overlap.

Use `theorem result [Selection]` and `prove_at fun c ix => …`. Give `ix` to the way that loads the pointer. The statement covers every slot. `--example --value idx=1` chooses one for the example. Use a fixed length from 1 to 16, one read-only table and one read-only target. The load uses the original index scaled by eight. Give only the index bound in `requires`. Leave out stack, calls, constants, position, signed and anywhere. `check` refuses a proof for one slot only, also if the slot is hidden in a definition or a structure of yours.

## What helps in the proof

| You need | You write |
|---|---|
| the length of `d` as a field | `c.call.d_count` |
| a position is not behind the end | `c.call.l_next_in`, for `position l.next in d` |
| your `requires` | `c.call.required`. If it names an argument: begin with `prove_at fun c => …` in place of `prove`, and use `c.required`. There the argument is its register, as in the ways |
| a pointer that may be NULL | `cases h : m0.c with`, and hand `h` to the way |
| a branch | `by_cases`, with the text of `whenK` |

- **Write constants as `1#32`, not `1`,** in the model and in `by_cases`. They mean the same, but `rw` does not see that.
- To show `result : r = …`, begin with `rw [model, ite_eq_left h]` or `ite_eq_right`. If two sides then only look alike, add `rfl`.
- After `List.set`, `simp` knows the new length: `List.length_set`.

## Two traps in the model

- **`List.set` past the end does nothing, without a word**, and `m.d[i]?.getD 0` gives 0 there. The ways ask you whether the *function* stays inside. For each index in the *model's own* text ask yourself whether it is `< length`, and say in the letter what happens if not.
- **If the function stores a position,** `Memory.lean` has a second statement, `Within`. The claim alone counts positions modulo 2^64, so it would also accept one that is 2^61 elements too far. Prove `theorem position : Within model := within fun call => …` beside `result`. `check` refuses the proof without it. Write both for the same model, and the printed statement as it is: `check` refuses any other one here. One more condition on the call goes into the description, with `requires`.

## The same function by hand and with `memory`

Four functions are proved twice in the examples. Start with the short form.

| Function | By hand | With `memory` | Lines of `Proof.lean`: by hand, with `memory` |
|---|---|---|---|
| `touch`: two structs, a pointer that may be NULL | [touch](examples/touch) | [short/touch](examples/short/touch) | 196, 17 |
| `sum`: a loop over an array | [sum](examples/sum) | [short/sum](examples/short/sum) | 214, 30 |
| `pick`: a table in the program file | [pick](examples/pick) | [short/pick](examples/short/pick) | 177, 10 |
| `hexdigit`: a table in a file that Linux loads at any address | [hexdigit](examples/hexdigit) | [short/hexdigit](examples/short/hexdigit) | 116, 19 |

The lines are counted without comments and empty lines. The description adds one to three. The command writes `Memory.lean` and `Example.lean`.

Both forms ask the same of the caller. **The short form doesn't promise two things that the long one does:**

- **The number of instructions.** By hand, the theorem for `touch` says 6 or 9, for `sum` 4 or 4n + 7, for `pick` and `hexdigit` 5. The short theorem says only that there is a run to the return address.
- **All the registers that stay as they were.** The short theorem says it of x18 to x30 and the stack pointer. By hand it holds from x3 on for `touch`, from x4 on for `sum`, and from x2 on for `pick` and `hexdigit`. A caller compiled from C expects nothing of x1 to x17. A caller written in assembly may.

Write the long form if the person needs one of the two, and say in the letter of the short one what is missing. Lean has not compared the two models of a function with each other.

## What to tell the person, besides chapter 11

1. **All areas lie apart,** if one of them is written: the structs, the arrays and the counter that a field points to. A pointer from one area into another, or into the struct itself, is not covered, except for a `position`.
2. **NULL:** without `or null` the pointer must not be NULL, also where the function does not look at it.
3. **Which area.** The one that the field pointed to **when the function was called**. Positions count from the start of the array at the call, also those afterwards.
4. **What stays:** everything that is only read, the bytes between the fields, and all other memory that the program can read.
5. **A length with a sign** (`int n`) is `I32`. If `n` is negative, the array has no elements. In the model the length is then `n.toInt.toNat`. Of an `I32` or a `U32` in a register only the lower half counts, and the caller may leave anything in the upper half. Look at what the function does with a negative number.
6. Each `requires`, in plain words. It is a condition on the caller, not something that you have shown.
