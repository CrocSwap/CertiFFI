# A pointer that stands in a struct

For a function such as `return q->len + q->slot->pos;`: the address of the second struct is itself read from memory. `listing` names `Works` for it, with `possible if`: the pointer must stand at a fixed offset. In `Works` the second struct has the place "where a field of the first one points".

Three complete examples. Lean has checked them.

| Example | Code | Shows |
|---|---|---|
| [ahead](examples/ahead) | `return q->len + q->slot->pos;` | both structs only read, the pointer is never NULL. **Start here.** |
| [touch](examples/touch) | `q->seen += 1; if (q->slot) { q->slot->err = 3; return q->slot->pos; } return 0;` | both structs written, the pointer may be NULL |
| [sum](examples/sum) | `for (i = 0; i < l->count; i++) r += l->item[i];` | an array whose start and length stand in a struct, with a loop |

## The statement

```lean
abbrev outer : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .read, false, false⟩
abbrev inner : Block := ⟨.stored (.reg 0) 8, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 4, 1, []⟩, ⟨20, 4, 1, []⟩], .read, false, false⟩
theorem result : Works code [] [outer, inner] [] [] [] false 2 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 4) value
```

A block is ⟨place, size, alignment, fields, use, may be NULL, loose⟩. A field is ⟨offset, size, number of elements, permitted values⟩; `[]` permits every value. **Fill in for your function:**

| What | Where | Example |
|---|---|---|
| the field that holds the pointer | `.stored (place of the first struct) OFFSET` | `.stored (.reg 0) 8` |
| size, alignment, fields of each struct | `24, 8, […]` | list every field, also those that the code doesn't touch |
| only read, or read and written | `.read` or `.update` | |
| may the pointer be NULL? | the first Bool of `inner` | then the model gets `none` or `some contents` |
| first register that is kept | the number after `false` | 2: x0 and x1 are overwritten |
| number of instructions | `some fun …`, or `none` if you don't name it | 4. It may depend on the contents: `touch` needs 6 or 9 |
| your model | `value` | the result, then the new contents of each struct: `()` if it is only read |

- Leave the last Bool, `loose`, at `false`. It would allow the function to destroy bytes that you named nowhere.
- `fun _ _ _ => 0` is the stack: these functions use none. **A function with a stack frame needs that number, and the 0 behind it in `Certified`.** This page doesn't show it.

**`Works` alone can be true and say nothing.** So prove `Certified`, as `Example.runs` does. It contains `Works`, a check of the statement by the kernel, and one call that meets every condition. What this call needs stands in [chapter 10](README.md#10-the-example-state).

## The proof: one new step

Everything is as in chapter 6, once for each struct. New is only how the second address gets its meaning:

```lean
have slot : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 8) 8 q.2.1[0] := (g0.holds (.inl rfl)).2.1 0 (by decide)
have there : inner.base s = q.2.1[0] := g0.pointer slot      -- the number in the field is the start of the second struct
```

| You need | You write |
|---|---|
| what field k holds at the call | `(g0.holds (.inl rfl)).2 … .2.1 0 (by decide)`, with k times `.2`; `.inr rfl` if the struct is also written |
| the second address | `g0.pointer slot` |
| "this load is allowed" | `g1.loadNow`, from what the memory holds at that moment |
| "this store is allowed" | `g1.store` |
| "this access lies in the named data" | `g1.span` |
| the contents after a store | `struct_store` for the struct that is written, `BlockHolds.away` for the other one |

**NULL.** Write `cases p with` before you introduce the conditions, and prove both cases. For `none` the caller gives no second struct, and all you know is that the pointer is 0. That is enough for the branch (`CompareValue.cbzX`).

**Two written structs.** After a store into one, show that the other is as before. It follows from the condition that they lie apart: `ApartAll.store`.

**If Lean runs into `maximum number of heartbeats`:** write a small theorem for the registers and one for the memory after each store, with all arguments named, as `registers7` and `memory7` in `touch`. In our case that took the proof from a time-out after 289 seconds to 38 seconds. There are other causes, also in a loop that only reads: see [slow-proofs.md](slow-proofs.md).

## What to tell the person, besides chapter 11

1. **Which struct.** The one at the address that the field held **when the function was called**. If the function itself stores to that field, also through another pointer, the model still speaks of the old one. Say so.
2. **What the caller must supply, at every call:** both structs, complete, at multiples of their alignment, below 2^55, mapped and readable, and writable if written. The second one also where the code doesn't look at it, but not if the pointer to it is NULL and your statement allows that.
3. **NULL.** Either "the pointer must not be NULL", or what happens then. In these examples the first pointer, in x0, must not be NULL. The library can allow that, too; then the second struct must be "may be NULL" as well.
4. **Two pointers to the same memory.** If both structs are only read, they may overlap. If one is written, the theorem holds **only if they don't overlap**. So a pointer from the struct back into itself is not covered. (The library can also say "these two are one and the same", with a second theorem. Not shown here.) Ask the person whether such calls occur, for example an empty ring.
5. **Freed memory.** Lean does not know whether the second struct was freed. The theorem needs only that its bytes can be read, and written if the function writes them.

## An array whose start and length stand in a struct

```lean
abbrev items : ArrayArg := ⟨4, .stored (.reg 0) 0, .stored (.reg 0) 8 4, .read⟩
theorem result : Works code [] [outer] [items] [] [] false 4 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some steps) value
```

An array is ⟨bytes in an element, place, length, use⟩. Here it starts where the field at 0 points, and its length is the unsigned number in the 4 bytes at 8. The model gets the elements as a list.

- `g0.pointer` gives the start, as above. **`ArrayGiven.count_field` gives the length:** the number in the field is the length of the list.
- `ArrayGiven.loadNow` and `.span` are the permissions for element `i`. They ask for `i < xs.length`, so the invariant of the loop must say how many elements are left.
- **The size of the length field counts.** With 8 bytes in place of 4 the number would contain the field behind it. The library's check of the statement refuses that here, but **not** a wrong field of the right size: `room` in place of `count` passes the check. That claim is false, and a theorem shows it, but the check does not see it. You must read the struct.
- **Tell the person:** start and length are those at the call. Every element must be readable, also if the function stops early. **The start must be a multiple of the element size and at most 2^55, also with length 0.** With length 0, NULL is fine. An empty list whose pointer was never set is not covered: the theorem asks this although the function does not look at the pointer then. If nothing is written, the array may lie over the struct itself. `sum/Example.lean` proves a call of each of these two kinds.

## Other lengths

The third part of an array says how many elements it has. Examples for a statement by hand:

| The array | You write |
|---|---|
| 16 bytes from x0 | `⟨1, .reg 0, .fixed 16, .read⟩` |
| as many bytes as x1 says, all 64 bits of it | `⟨1, .reg 0, .reg 1, .read⟩` |
| as many bytes as an `int` in x1 says: only the lower half counts, and a negative number means none | `⟨1, .reg 0, .computed (.reg 1 32 true) 0 1 1, .read⟩` |
| from x0 up to the address in x1, which is behind the last element | `⟨1, .reg 0, .endAt 1, .read⟩` |
| a text from x0 that ends with a byte 0 | `⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩` |
| the same, but at most as many bytes as x1 says | `⟨1, .reg 0, .upTo [(0, 0)] (some (.reg 1)), .read⟩` |
| 256 bytes that begin 136 bytes behind the address in x0 | `⟨1, .after (.reg 0) 136, .fixed 256, .read⟩`, see below |

**A place that is counted from a pointer (`.after`, `.before`) has the address 0 if the pointer is NULL,** in the example not 136. The function itself still reads at 136. So without a condition the statement can be false for NULL, and tests with ordinary calls don't show it. If your function doesn't check for NULL, put this into `allowed`, in place of `fun _ _ _ => True`:

```lean
fun s _ _ => (Claim.arg 64 s 0).toNat ≠ 0
```

Then the statement leaves out calls with NULL, and `check` says so. Tell the person that the pointer must not be NULL.

`[(0, 0)]` are the values that end the text, from 0 to 0. **The element that ends it belongs to the list,** so a text of 3 letters gives a list of 4. With a limit the list may also end without it. In a proof write `Ranges.has [(0, 0)] n`, not `[(0, 0)].has n`, and open it with `simp [Ranges.has]`; `decide` alone can't do it. The comment at `Length` in `CertiFFI/Card/Entry/CallSafety/Works.lean` says exactly what each form means.

Not shown here, and not tried by hand by us: two steps one after the other, a pointer that the function changes and then follows, an array that is written, lists.
