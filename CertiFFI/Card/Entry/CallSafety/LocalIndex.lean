/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ReadPresent
public import CertiFFI.Card.Entry.CallSafety.JointFrame
public import CertiFFI.Card.Entry.CallSafety.JointLocalStep
public import CertiFFI.Card.Entry.CallSafety.JointData
public import CertiFFI.Card.Entry.CallSafety.MemoryValues
public import CertiFFI.Card.Entry.CallSafety.Table

/-! Rules for an array on the function's own stack that is read and written at a COMPUTED place (`t[n++] = c`, `h[x & 15] += 1`). The length stays a variable: no rule lists the elements, so a table of 4 KB costs
what a table of 128 bytes costs. `LocalRow s N V k size xs`: `k` bytes above the lowest byte of the `N` lent ones stand the elements `xs`, each of `size` bytes. The list may be only the part that the function has filled.
What stood in the array before the function wrote it is never known: `unknownEntry` and `unknownAt` give SOME list. `StackGiven` alone does not give one, the entry `At` is needed.
Nothing here is a claim about a function: `Works` speaks only of the lent stack. How to use it: docs/by-hand/local-arrays.md. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Claim.Memory PathCall
open Versions (Present wordView Effect)
set_option autoImplicit false

/-- The first element starts k bytes from the bottom of the lent stack.
The list may describe just the initialized prefix. -/
structure LocalRow (s : State) (N : Nat) (V : Bytes) (k size : Nat)
    (xs : List (BitVec (size * 8))) : Prop where
  fit : k + size * xs.length ≤ N
  lane : k % size = 0
  words : StoreLoop.Words V (below s N + BitVec.ofNat 64 k) size xs

namespace LocalRow
variable {s v : State} {E : Env} {N k size i n m j z : Nat} {V U : Bytes}
  {xs ys : List (BitVec (size * 8))} {p : BitVec 64} {mine rest : List Area}

theorem empty (hk : k ≤ N) (lane : k % size = 0) :
    LocalRow s N V k size [] :=
  ⟨by simpa using hk, lane, fun i h => False.elim (Nat.not_lt_zero i h)⟩

/-- Reconstruct unknown elements only where bytes exist. -/
theorem unknown (fit : k + size * n ≤ N) (lane : k % size = 0)
    (bytes : Present V (below s N + BitVec.ofNat 64 k) (size * n)) :
    ∃ xs : List (BitVec (size * 8)), xs.length = n ∧ LocalRow s N V k size xs := by
  let base := below s N + BitVec.ofNat 64 k
  let f := fun i : Fin n => number V (base + BitVec.ofNat 64 (size * i.val)) size
  refine ⟨List.ofFn f, List.length_ofFn, ⟨by rw [List.length_ofFn]; exact fit, lane, ?_⟩⟩
  intro i hi
  have lt : i < n := by simpa only [List.length_ofFn] using hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  have w := (bytes.slice (size * i) size (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left size lt)).word
  change wordView V _ _ (number V _ size)
  rw [number_of_view w]
  exact w

theorem presentPatch {a b : BitVec 64} {f : Nat → BitVec 8}
    (h : Present V a n) (eq : U = patch V b m f) : Present U a n := by
  subst U
  intro i hi
  unfold patch
  split
  · rfl
  · exact h i hi

theorem low (h : LocalRow s N V k size xs) (room : StackGiven N E s) :
    (below s N + BitVec.ofNat 64 k).toNat + size * xs.length ≤ 2^55 := by
  have := h.fit
  have bound := room.bytes.low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fits (h : LocalRow s N V k size xs) (hi : i < xs.length) :
    k + size * i + size ≤ N := by
  have step := Nat.mul_le_mul_left size (show i + 1 ≤ xs.length from hi)
  rw [Nat.mul_succ] at step
  have := h.fit
  omega

theorem aligned (lane : k % size = 0) (i : Nat) : (k + size * i) % size = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero lane) (Nat.dvd_mul_right _ _))

theorem access (h : LocalRow s N V k size xs) (room : StackGiven N E s)
    (mem : frameArea s N ∈ mine) (unit : 16 % size = 0) (hi : i < xs.length)
    (loc : p = below s N + BitVec.ofNat 64 (k + size * i)) :
    SpanAt (InAreas mine) p size size ∧ WriteNormalOK E s p size :=
  frame_at room mem _ _ _ (h.fits hi) (aligned h.lane i) unit loc

theorem cell (h : LocalRow s N V k size xs) (hi : i < xs.length) :
    Cell s N V (k + size * i) size xs[i] := by
  unfold Cell
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact h.words.get hi

theorem load (h : LocalRow s N V k size xs) (room : StackGiven N E s)
    (mem : frameArea s N ∈ mine) (unit : 16 % size = 0) (hi : i < xs.length)
    (loc : p = below s N + BitVec.ofNat 64 (k + size * i)) :
    SpanAt (InAreas mine) p size size ∧ ReadOK s V p size xs[i] :=
  ⟨(h.access room mem unit hi loc).1, localLoad room loc (h.fits hi) (h.cell hi)⟩

/-- The concrete store lies inside this entire region. Clients need no
information about the index to preserve disjoint slots. -/
structure Wrote (s : State) (N : Nat) (V U : Bytes) (k len : Nat) : Prop where
  fit : k + len ≤ N
  changeAt : ∃ off width f, k ≤ off ∧ off + width ≤ k + len ∧
    U = patch V (below s N + BitVec.ofNat 64 off) width f

theorem Wrote.others (w : Wrote s N V U k n) (mem : frameArea s N ∈ mine)
    (old : OthersUnchanged s mine V) : OthersUnchanged s mine U := by
  obtain ⟨fit, off, width, f, _, le, rfl⟩ := w
  exact old.store mem rfl (Nat.le_trans le fit) (Effect.ofPatch V _ width f)

theorem Wrote.kept (w : Wrote s N V U k n) (room : StackGiven N E s)
    (sep : ApartAll [] (ownAll s N rest))
    (bounds : ∀ a ∈ rest, a.start.toNat + a.size ≤ 2^55) : Kept V U rest := by
  obtain ⟨fit, off, width, f, _, le, rfl⟩ := w
  intro a mem
  apply (Effect.ofPatch V _ width f).keep
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  exact sep.store (i := 0) (j := j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj)
    (Nat.succ_ne_zero j).symm rfl (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩)
    room.bytes.low (bounds _ mem) (Nat.le_trans le fit)

theorem Wrote.array {a : ArrayArg} {us : List (BitVec (a.size * 8))}
    (w : Wrote s N V U k n) (room : StackGiven N E s)
    (sep : ApartAll [] (ownAll s N rest)) (bounds : ∀ c ∈ rest, c.start.toNat + c.size ≤ 2^55)
    (mem : (⟨a.use.writes, a.place.address s, a.size * m⟩ : Area) ∈ rest)
    (row : ArrayHolds s a V m us) : ArrayHolds s a U m us := by
  obtain ⟨len, words⟩ := row
  refine ⟨len, words_same words ?_⟩
  rw [len]
  exact w.kept room sep bounds _ mem

/-- Preserve the fields and padding of a caller block, for either access mode. -/
theorem Wrote.block {b : Block} {x : Contents b.parts} {writes : Bool}
    (w : Wrote s N V U k n) (room : StackGiven N E s)
    (sep : ApartAll [] (ownAll s N rest)) (bounds : ∀ c ∈ rest, c.start.toNat + c.size ≤ 2^55)
    (mem : (⟨writes, b.base s, b.size⟩ : Area) ∈ rest)
    (old : BlockHolds s b V x) (inside : Inside b.size b.parts) : BlockHolds s b U x := by
  apply struct_stays (rest := [⟨true, b.base s, b.size⟩]) old _ List.mem_cons_self inside
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact w.kept room sep bounds ⟨writes, b.base s, b.size⟩ mem

theorem Wrote.cell (w : Wrote s N V U k n) (room : StackGiven N E s)
    {x : BitVec (z * 8)} (old : Cell s N V j z x) (fit : j + z ≤ N)
    (away : j + z ≤ k ∨ k + n ≤ j) : Cell s N U j z x := by
  obtain ⟨full, off, width, f, lo, hi, eq⟩ := w
  have := room.bytes.low
  exact cell_keep old (by omega) (by omega) (p := below s N + BitVec.ofNat 64 off)
    (j := off) (size := width) rfl eq

theorem Wrote.slot (w : Wrote s N V U k n) (room : StackGiven N E s)
    {x : BitVec 64} (old : Slot s N V j x) (fit : j + 8 ≤ N)
    (away : j + 8 ≤ k ∨ k + n ≤ j) : Slot s N U j x := by
  obtain ⟨full, off, width, f, lo, hi, eq⟩ := w
  have := room.bytes.low
  exact slot_keep (j := off) (size := width) old (by omega) (by omega) rfl eq

theorem Wrote.row (w : Wrote s N V U j n) (room : StackGiven N E s)
    (h : LocalRow s N V k size xs) (away : k + size * xs.length ≤ j ∨ j + n ≤ k) :
    LocalRow s N U k size xs := by
  refine ⟨h.fit, h.lane, ?_⟩
  intro t ht
  rw [List.getElem?_eq_getElem ht, Option.getD_some, BitVec.add_assoc, ← BitVec.ofNat_add]
  have le := Nat.mul_le_mul_left size (show t + 1 ≤ xs.length from ht)
  rw [Nat.mul_succ] at le
  exact w.cell room (h.cell ht) (h.fits ht) (by omega)

/-- The store proof uses Words.set once, regardless of the length. -/
theorem store (h : LocalRow s N V k size xs) (room : StackGiven N E s)
    (hi : i < xs.length) (loc : p = below s N + BitVec.ofNat 64 (k + size * i))
    {d x : BitVec (size * 8)} (data : d = x)
    (view : U = patch V p size fun t => d.extractLsb' (8 * t) 8) :
    LocalRow s N U k size (xs.set i x) ∧ Wrote s N V U k (size * xs.length) := by
  have le := Nat.mul_le_mul_left size (show i + 1 ≤ xs.length from hi)
  rw [Nat.mul_succ] at le
  subst p
  refine ⟨⟨by rw [List.length_set]; exact h.fit, h.lane, ?_⟩,
    h.fit, k + size * i, size, _, by omega, by omega, view⟩
  have bound := room.bytes.low
  have fit := h.fits hi
  subst U
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact h.words.set (h.low room) hi (stored_view V _ size data (by omega)) (Effect.ofWord V _ size d)

theorem take (h : LocalRow s N V k size xs) (le : m ≤ xs.length) :
    LocalRow s N V k size (xs.take m) := by
  have len : (xs.take m).length = m := by rw [List.length_take, Nat.min_eq_left le]
  refine ⟨?_, h.lane, ?_⟩
  · rw [len]
    have := h.fit
    have := Nat.mul_le_mul_left size le
    omega
  intro t ht
  have lt : t < xs.length := (Nat.lt_of_lt_of_le (len ▸ ht : t < m) le)
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_take]
  exact h.words.get lt

theorem drop (h : LocalRow s N V k size xs) (le : m ≤ xs.length) :
    LocalRow s N V (k + size * m) size (xs.drop m) := by
  refine ⟨?_, aligned h.lane m, ?_⟩
  · rw [List.length_drop, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' le]
    exact h.fit
  intro t ht
  have lt : m + t < xs.length := by rw [List.length_drop] at ht; omega
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_drop,
    BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 (size * m)),
    ← BitVec.ofNat_add, ← Nat.mul_add]
  exact h.words.get lt

theorem append (h : LocalRow s N V k size xs)
    (next : LocalRow s N V (k + size * xs.length) size ys) :
    LocalRow s N V k size (xs ++ ys) := by
  refine ⟨?_, h.lane, words_append h.words ?_⟩
  · rw [List.length_append, Nat.mul_add, ← Nat.add_assoc]
    exact next.fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact next.words

/-- A wide store can start a new row. The element list uses little endian
lanes. It works for an arbitrary value and any exact multiple of size. -/
def lanes (size m : Nat) {z : Nat} (d : BitVec (z * 8)) : List (BitVec (size * 8)) :=
  List.ofFn fun t : Fin m => d.extractLsb' (8 * (size * t.val)) (size * 8)

theorem lanes_length (size m : Nat) {z : Nat} (d : BitVec (z * 8)) :
    (lanes size m (z := z) d).length = m := List.length_ofFn

theorem wide (room : StackGiven N E s) (fit : k + z ≤ N) (lane : k % size = 0)
    (width : z = size * m) (loc : p = below s N + BitVec.ofNat 64 k)
    {d x : BitVec (z * 8)} (data : d = x)
    (view : U = patch V p z fun t => d.extractLsb' (8 * t) 8) :
    LocalRow s N U k size (lanes size m (z := z) x) ∧ Wrote s N V U k z := by
  have := room.bytes.low
  have whole := cell_of_store loc view data (by omega)
  subst p
  refine ⟨⟨by rw [lanes_length, ← width]; exact fit, lane, ?_⟩,
    fit, k, z, _, Nat.le_refl _, Nat.le_refl _, view⟩
  intro t ht
  have lt : t < m := by rwa [lanes_length] at ht
  rw [List.getElem?_eq_getElem ht, Option.getD_some]
  unfold lanes at ht ⊢
  rw [List.getElem_ofFn]
  exact Versions.wordView.lane whole (size * t) size (by
    rw [width, ← Nat.mul_succ]; exact Nat.mul_le_mul_left size lt)

/-- Replace m consecutive elements without inspecting the other entries. -/
theorem wideStore (h : LocalRow s N V k size xs) (room : StackGiven N E s)
    (bound : i + m ≤ xs.length) (width : z = size * m)
    (loc : p = below s N + BitVec.ofNat 64 (k + size * i))
    {d x : BitVec (z * 8)} (data : d = x)
    (view : U = patch V p z fun t => d.extractLsb' (8 * t) 8) :
    LocalRow s N U k size (xs.take i ++ (lanes size m (z := z) x ++ xs.drop (i + m))) ∧
    Wrote s N V U (k + size * i) z := by
  have len : (xs.take i).length = i := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have fit : k + size * i + z ≤ N := by
    have := Nat.mul_le_mul_left size bound
    rw [Nat.mul_add] at this
    have := h.fit
    omega
  obtain ⟨middle, wr⟩ := wide room fit (aligned h.lane i) width loc data view
  have left := wr.row room (h.take (m := i) (by omega)) (Or.inl (by rw [len]; exact Nat.le_refl _))
  have right := wr.row room (h.drop bound) (Or.inr (by rw [Nat.mul_add]; omega))
  refine ⟨left.append ?_, wr⟩
  rw [len]
  apply middle.append
  rw [lanes_length, Nat.add_assoc, ← Nat.mul_add]
  exact right

/-- Grow a known prefix by one element. No byte of the next slot has
to be read first. -/
theorem push (h : LocalRow s N V k size xs) (room : StackGiven N E s)
    (fit : k + size * xs.length + size ≤ N)
    (loc : p = below s N + BitVec.ofNat 64 (k + size * xs.length))
    {d x : BitVec (size * 8)} (data : d = x)
    (view : U = patch V p size fun t => d.extractLsb' (8 * t) 8) :
    LocalRow s N U k size (xs ++ [x]) ∧ Wrote s N V U (k + size * xs.length) size := by
  have := room.bytes.low
  have one := cell_of_store loc view data (by omega)
  subst p
  have wr : Wrote s N V U (k + size * xs.length) size :=
    ⟨fit, _, _, _, Nat.le_refl _, Nat.le_refl _, view⟩
  refine ⟨(wr.row room h (Or.inl (Nat.le_refl _))).append
    ⟨by simpa only [List.length_singleton, Nat.mul_one] using fit, aligned h.lane _, ?_⟩, wr⟩
  intro t ht
  have ht : t < 1 := ht
  obtain rfl : t = 0 := by omega
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact one

/-! Call boundaries. `m` is an element count. `n` counts bytes from
the top of the frame to the base of the array. -/
variable {out w : StateSnap} {target pc next : BitVec 64} {F r : Nat}
  {fs : List Claim.Code} {wr : Bool}

theorem give {a : ArrayArg} {us : List (BitVec (a.size * 8))}
    (h : LocalRow s N out.V k a.size us) (room : StackGiven N E s)
    (enter : Entry E target pc s out v) (le : m ≤ us.length)
    (base : k = N - n) (top : n ≤ N) (unit : 16 % a.size = 0) (lane : n % a.size = 0)
    (place : a.place = .reg r) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = below s n)
    (count : Joint.Counted a v (us.take m)) :
    ArrayGiven a (Claim.only E fs next) v (us.take m) := by
  have front := h.take le
  have fit := front.fit
  apply localGiven enter room top (by omega) unit lane place ne pointer count
  intro _
  rw [below_up room top, ← base]
  exact front.words

theorem across (h : LocalRow s N out.V k size xs)
    (done : LocalAfter s N F n z wr rest out w) (inFrame : N - F ≤ k)
    (away : wr = false ∨ k + size * xs.length ≤ N - n ∨ N - n + z ≤ k) :
    LocalRow s N w.V k size xs := by
  refine ⟨h.fit, h.lane, ?_⟩
  intro t ht
  have le := Nat.mul_le_mul_left size (show t + 1 ≤ xs.length from ht)
  rw [Nat.mul_succ] at le
  rw [List.getElem?_eq_getElem ht, Option.getD_some, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply done.beside (by omega) (h.fits ht) _ (h.cell ht)
  rcases away with a | a | a
  · exact Or.inl a
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem readBack (h : LocalRow s N out.V k size xs)
    (done : LocalAfter s N F n (size * m) false rest out w) (inFrame : N - F ≤ k) :
    LocalRow s N w.V k size xs := h.across done inFrame (Or.inl rfl)

theorem updateBack (h : LocalRow s N out.V k size xs) (room : StackGiven N E s)
    (enter : Entry E target pc s out v) (done : LocalAfter s N F n (size * m) true rest out w)
    (inFrame : N - F ≤ k) (base : k = N - n) (top : n ≤ N) (le : m ≤ xs.length)
    (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = below s n)
    (eq : ∀ q, IsaWitness.Release.Export.KitMem.Untagged q → w.V q = V q)
    (len : ys.length = m) (after : StoreLoop.Words V ((Place.reg r).address v) size ys) :
    LocalRow s N w.V k size (ys ++ xs.drop m) := by
  have bound := Nat.mul_le_mul_left size le
  have fit := h.fit
  have changed := localAfter (w := w) (size := size) (ys := ys) (n := m) enter room top (by omega) ne pointer eq len after
  have front : LocalRow s N w.V k size ys := by
    refine ⟨by rw [len]; omega, h.lane, ?_⟩
    rw [base, ← below_up room top]
    exact changed.2
  apply front.append
  rw [len]
  exact (h.drop le).across done (by omega) (Or.inr (Or.inr (by rw [base]; exact Nat.le_refl _)))

/-! Convert effective addresses before rewriting the memory goals.
For unscaled offsets use sh = 0 and a byte offset in the register. -/
variable {g : Vector (BitVec 64) 31} {rm sh : Nat} {x : BitVec 64}

theorem scaled (base : p = below s N + BitVec.ofNat 64 k)
    (scale : 2 ^ sh * x.toNat = size * i) :
    p + (x <<< sh) = below s N + BitVec.ofNat 64 (k + size * i) := by
  rw [Table.shift_addr, Table.addr, base, scale, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem regX (base : p = below s N + BitVec.ofNat 64 k)
    (hr : rm < 31) (val : g[rm] = x) (hs : sh ≤ 3)
    (scale : 2 ^ sh * x.toNat = size * i) :
    p + regOffsetG (BitVec.ofNat 5 rm) 3#3 sh g =
      below s N + BitVec.ofNat 64 (k + size * i) := by
  rw [index_offset hr (Nat.le_trans hs (by decide)) rfl val]
  exact scaled base scale

theorem regU (base : p = below s N + BitVec.ofNat 64 k)
    (hr : rm < 31) (val : g[rm] = x) (hs : sh ≤ 3)
    (scale : 2 ^ sh * (x.setWidth 32).toNat = size * i) :
    p + regOffsetG (BitVec.ofNat 5 rm) 2#3 sh g =
      below s N + BitVec.ofNat 64 (k + size * i) := by
  rw [index_low hr (Nat.le_trans hs (by decide)) rfl val]
  apply scaled base
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  exact scale

theorem regS (base : p = below s N + BitVec.ofNat 64 k)
    (hr : rm < 31) (val : g[rm] = x) (hs : sh ≤ 3)
    (pos : (x.setWidth 32).toNat < 2^31)
    (scale : 2 ^ sh * (x.setWidth 32).toNat = size * i) :
    p + regOffsetG (BitVec.ofNat 5 rm) 6#3 sh g =
      below s N + BitVec.ofNat 64 (k + size * i) := by
  have sign : (x.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  rw [index_signed hr (Nat.le_trans hs (by decide)) rfl val,
    BitVec.signExtend_eq_setWidth_of_msb_false sign]
  apply scaled base
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  exact scale

/-- SXTW also works from an interior base with a negative displacement.
The equation is in integers so no truncating natural subtraction is needed. -/
theorem regSFrom (base : p = below s N + BitVec.ofNat 64 j)
    (hr : rm < 31) (val : g[rm] = x) (hs : sh ≤ 3)
    (scale : (j : Int) + ((2 ^ sh : Nat) : Int) * (x.setWidth 32).toInt =
      ((k + size * i : Nat) : Int)) :
    p + regOffsetG (BitVec.ofNat 5 rm) 6#3 sh g =
      below s N + BitVec.ofNat 64 (k + size * i) := by
  rw [index_signed hr (Nat.le_trans hs (by decide)) rfl val, Table.shift_addr,
    Table.addr, base, BitVec.add_assoc, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  have eq := congrArg (BitVec.ofInt 64) scale
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast] at eq
  exact congrArg (below s N + ·) eq

theorem walk (ptr : p = below s N + BitVec.ofNat 64 (k + size * i)) :
    p + BitVec.ofNat 64 size = below s N + BitVec.ofNat 64 (k + size * (i + 1)) := by
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]

theorem previous (ptr : p = below s N + BitVec.ofNat 64 (k + size * (i + 1))) :
    p - BitVec.ofNat 64 size = below s N + BitVec.ofNat 64 (k + size * i) := by
  rw [ptr, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

theorem sturb (ptr : p = below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (i + 1)) :
    p + BitVec.ofInt 64 (-1) = below s N + BitVec.ofNat 64 (k + 1 * i) := by
  rw [ptr, Nat.one_mul, BitVec.ofNat_add i 1, ← BitVec.add_assoc,
    BitVec.add_assoc _ (BitVec.ofNat 64 1),
    show BitVec.ofNat 64 1 + BitVec.ofInt 64 (-1) = 0#64 by decide,
    BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem reverseByte (ptr : p = below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 n)
    (hi : i < n) :
    p + ~~~(BitVec.ofNat 64 i) = below s N + BitVec.ofNat 64 (k + 1 * (n - 1 - i)) := by
  rw [ptr, Nat.one_mul, BitVec.ofNat_add k, ← BitVec.add_assoc,
    BitVec.add_assoc _ (BitVec.ofNat 64 n)]
  apply congrArg ((below s N + BitVec.ofNat 64 k) + ·)
  rw [show n = (n - 1 - i) + (i + 1) by omega] -- normalize the first offset
  rw [show n - 1 - i + (i + 1) - 1 - i = n - 1 - i by omega,
    BitVec.ofNat_add, BitVec.add_assoc]
  have cancel : BitVec.ofNat 64 (i + 1) + ~~~(BitVec.ofNat 64 i) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change _ = 0
    omega
  rw [cancel, BitVec.add_zero]

end LocalRow

open Claim (Code Loaded only)
variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k N most kept : Nat}
  {f : Code} {reaches : List Code} {s u : State} {out : StateSnap} {rest : List Area} {ps : List Part} {y : Contents ps} {V U : Bytes}

section Call
variable {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits} {r F m : Nat} {use : Use}

/-- The register-length variant of JointLocalStep.callLocalArray. Use LocalRow.take
for the front of a longer row. The callee may read, write or update it. -/
theorem callLocalCount {size count lenReg : Nat}
    {allowed : State → Ins [] → Rows [⟨size, .reg r, .reg lenReg, use⟩] → Prop} {stack : State → Ins [] → Rows [⟨size, .reg r, .reg lenReg, use⟩] → Nat}
    {value : State → Ins [] → Rows [⟨size, .reg r, .reg lenReg, use⟩] → answer.Value × Outs [] × Results [⟨size, .reg r, .reg lenReg, use⟩]}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true) (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [] [⟨size, .reg r, .reg lenReg, use⟩] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (now : OthersUnchanged s (ownAll s N rest) out.V) (sep : ApartAll [] (ownAll s N rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (inFrame : m ≤ F) (sz : size * count ≤ m) (unit : 16 % size = 0) (even : m % size = 0) (ne : r ≠ 30)
    (pointer : Claim.reg 64 out.g r = below s m) (xs : List (BitVec (size * 8))) (len : xs.length = count)
    (row : LocalRow s N out.V (N - m) size xs)
    (nr : lenReg ≠ 30) (amount : (Claim.reg 64 out.g lenReg).toNat = count)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v () (xs, ()) ∧ stack v () (xs, ()) ≤ most ∧ stack v () (xs, ()) % 16 = 0) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧ Recorded plan E (InAreas (ownAll s N rest)) n u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ Run E (k + n) s d ∧ atSnap s w d ∧
      Left [] [⟨size, .reg r, .reg lenReg, use⟩] answer results free18 kept (stack v () (xs, ())) (Layout.pc base t i + 4#64) v out w () (xs, ())
        (value v () (xs, ())) ∧ LocalAfter s N F m (size * count) use.writes rest out w := by
  subst len
  have start (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (Place.reg r).address v = below s m := (enter.argAt ne 64).trans pointer
  have grant (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      ArrayGiven ⟨size, .reg r, .reg lenReg, use⟩ (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs := by
    apply localGiven enter room (by omega) sz unit even rfl ne pointer
    · change (Claim.arg 64 v lenReg).toNat = xs.length
      rw [enter.argAt nr, amount]
    · intro _
      rw [below_up room (m := m) (by omega)]
      exact row.words
  obtain ⟨v, d, w, n, enter, go, log, next, path', snap', left, others, keeps⟩ :=
    callFrameAt (more := []) (blocks := []) (arrays := [⟨size, .reg r, .reg lenReg, use⟩]) (F := F) (most := most) caller good det loaded live ok back
      (fun _ _ => worksAt cert) (fun _ h => nomatch h) saves cursor path snap now sep room fit whole lane sp () (xs, ()) numbers
      (fun v enter => ⟨trivial, grant v enter, trivial⟩) (fun _ => 0)
      (fun v enter j hj => by
        have hj : j < 1 := hj
        obtain rfl : j = 0 := by omega
        refine ⟨Nat.succ_pos _, fun _ => rfl, fun q h => ?_⟩
        have h : Claim.bytes ((Place.reg r).address v) (size * xs.length) q := h
        rw [start v enter] at h
        obtain ⟨j, hj, rfl⟩ := h
        refine ⟨F - m + j, by show F - m + j < F; omega, ?_⟩
        show below s m + _ = below s F + _
        rw [below_up room (m := m) (by omega), below_up room (m := F) (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        omega)
      (fun v enter a b ha hb lt _ => by
        have hb : b < 1 := hb
        omega)
  refine ⟨v, d, w, n, enter, go, log, next, path', snap', left, LocalAfter.slots room (by omega) (by omega) sz others fun j hj q h far => ?_⟩
  refine keeps j hj q h fun a ha same wr => ?_
  have ha : a < 1 := ha
  obtain rfl : a = 0 := by omega
  show ¬ Claim.bytes ((Place.reg r).address v) (size * xs.length) q
  rw [start v enter]
  exact far same.symm wr
end Call
end CertiFFI.Card.Entry.CallSafety.Joint

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Interrupt
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Joint.EntryBytes
private abbrev rd : Translate.Access := ⟨false,true,false,true⟩
private abbrev wr : Translate.Access := ⟨false,false,true,true⟩

private theorem readable (c : Translate.Cfg) (t : TablePerms) (d : Nat)
    (hw : (c.el0Perms t d).w = true) : (c.el0Perms t d).r = true := by
  simp only [Translate.Cfg.el0Perms, Bool.and_eq_true, beq_iff_eq] at hw
  simp only [Translate.Cfg.el0Perms, hw.1, hw.2]; decide

private theorem readWalk (c : Translate.Cfg) (m : PhysMem) (q : BitVec 64)
    (h : (okResult (translate c m wr q)).isSome) :
    (okResult (translate c m rd q)).isSome := by
  have same : c.vaOutOfRange rd q = c.vaOutOfRange wr q := rfl
  unfold translate at h ⊢
  rw [same]
  split at h
  · cases h
  rename_i pass
  rw [ite_eq_right pass]
  rcases e : c.walkFrom m q 4 c.startLevel c.tableBase0 {} with ⟨reads, ⟨k,l⟩ | ⟨level,a,d,t⟩⟩
  · rw [e] at h
    cases h
  rw [e] at h
  cases hw : (c.el0Perms t d.toNat).w with
  | true => simp [okResult, rd, readable c t d.toNat hw]
  | false =>
    cases ha : (c.ha && !d.toNat.testBit 10) <;>
      simp [okResult, wr, hw, ha] at h

private theorem backed {s : State} {c : Translate.Cfg} {q : BitVec 64}
    (db : DataMemoryBacked s) (cfg : cfgAt s q = some c)
    {pa : Nat} {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf s) rd q) = some (pa,u)) :
    BackedRam s pa := by
  unfold okResult at ok
  split at ok
  · rename_i a attrs ng gp upd alt
    cases ok
    have h := (db.pageBacked q c cfg rd rfl ⟨.ok pa attrs ng gp,u⟩
      (by rw [alt]; exact List.mem_cons_self) pa attrs ng gp rfl).2
    have b := h (pa % 4096) (Nat.mod_lt _ (by decide))
    rwa [pageBase, Nat.mul_comm, Nat.div_add_mod] at b
  · cases ok

private theorem present {s : State} {q : BitVec 64}
    (db : DataMemoryBacked s) (dis : Separated s)
    (low : q.getLsbD 55 = false) (h : (el0Write? s q).isSome) :
    (el0ReadByte? s q).isSome := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (db.cfg q)
  simp only [el0Write?, hc, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨⟨a,u⟩,ok⟩ := Option.isSome_iff_exists.mp (readWalk c (memOf s) q h)
  obtain ⟨mem,io⟩ := backed db hc ok
  have pa : el0ReadPA? s q = some a := by
    unfold rd at ok
    simp only [el0ReadPA?, hc, Option.bind_eq_bind, Option.bind_some, ok]
    rfl
  change (OSWitness.Machine.userMem s q).isSome
  rw [rawRead dis low, pa, Option.bind_some, io]
  exact mem

end CertiFFI.Card.Entry.CallSafety.Joint.EntryBytes
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk.OpStep
open Claim.Memory
namespace CertiFFI.Card.Entry.CallSafety.Joint.LocalRow
variable {E : Env} {s v : State} {pc : BitVec 64} {N k size n : Nat}

/-- At supplies the physical backing that a bare StackGiven lacks.
Use this at entry to get unknown values, with no condition on their bits. -/
theorem stackPresent (enter : At E pc s) (room : StackGiven N E s) :
    Versions.Present (Claim.memory s) (below s N) N := by
  obtain ⟨_,_,_,cur⟩ := enter
  obtain ⟨_,_,_,start⟩ := cur.ready.start
  intro j hj
  have byte := room.bytes.byte j hj
  have wr := byte.wr 0 (by decide)
  rw [BitVec.add_zero] at wr
  exact EntryBytes.present start.H.hdataBacked
    (fun v a _ pa c cfg d hd i hi => cur.sep v v c a cfg pa d hd i hi)
    (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := byte.low; omega)).low wr

/-- These are precisely the conditions needed for a full row in a byte view. -/
theorem unknown_iff {V : Bytes} :
    (∃ xs : List (BitVec (size * 8)), xs.length = n ∧ LocalRow s N V k size xs) ↔
      k + size * n ≤ N ∧ k % size = 0 ∧
        Versions.Present V (below s N + BitVec.ofNat 64 k) (size * n) := by
  constructor
  · rintro ⟨xs,rfl,row⟩
    exact ⟨row.fit,row.lane,words_present row.words⟩
  · rintro ⟨fit,lane,h⟩
    exact unknown fit lane h

theorem unknownEntry (enter : At E pc s) (room : StackGiven N E s)
    (fit : k + size * n ≤ N) (lane : k % size = 0) :
    ∃ xs : List (BitVec (size * 8)), xs.length = n ∧ LocalRow s N (Claim.memory s) k size xs :=
  unknown fit lane ((stackPresent enter room).slice k _ fit)

/-- A reached snapshot can contain stores and an adjusted SP. Its
addresses are still measured from the SP of the original call. -/
theorem unknownAt {t : StateSnap} (enter : At E pc s) (room : StackGiven N E s)
    (snap : atSnap s t v) (fit : k + size * n ≤ N) (lane : k % size = 0) :
    ∃ xs : List (BitVec (size * 8)), xs.length = n ∧ LocalRow s N t.V k size xs := by
  have h := stackPresent enter room
  obtain ⟨_,_,_,cur⟩ := enter
  apply unknown fit lane
  apply Versions.Present.slice (n := N) _ k _ fit
  apply Versions.presentAtSnap snap room.bytes.low
  intro j hj
  apply snap.1.readPresent cur.sep _ (h j hj)
  apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
  have := room.bytes.low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end CertiFFI.Card.Entry.CallSafety.Joint.LocalRow
end
