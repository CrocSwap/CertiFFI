/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructRules
public import CertiFFI.Card.Interrupt.SpanAt

/-! Rules for proofs about BUFFERS behind the structs of an array (`Buffered`, WorksStructs.lean): from the premise of the claim to what a loop needs. For buffer `k` of struct `i`: is it there, how long is it, which value has byte `j`,
may it be read, does it lie in the areas of the claim, and apart from each area that is written. The two fields are named by the numbers that stand in memory at the call: `ptr` and `len`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {t : StructArray} {E : Env} {s : State} {xs : List (StructRow t)} {P : BitVec 64 → Prop}

/-- The address that struct `i` holds for this buffer. -/
def StructArray.ptr (t : StructArray) (s : State) (i : Nat) (b : Buffered) : BitVec 64 := number (memory s) ((t.at i).base s + BitVec.ofNat 64 b.pointer) 8
/-- The number of bytes that struct `i` holds for this buffer, read without a sign. -/
def StructArray.len (t : StructArray) (s : State) (i : Nat) (b : Buffered) : Nat := (number (memory s) ((t.at i).base s + BitVec.ofNat 64 b.count.1) b.count.2).toNat
theorem StructArray.buffer_place (t : StructArray) (i : Nat) (b : Buffered) (there : (t.at i).base s ≠ 0) : (t.buffer i b).place.address s = t.ptr s i b := by
  show (if (t.at i).base s = 0 then 0 else _) = _
  exact ite_eq_right there
/-- Without `only` each struct has the buffer. -/
theorem StructArray.has_always (t : StructArray) (s : State) (i : Nat) {b : Buffered} (h : b.only = none) : t.Has s i b := by
  unfold StructArray.Has; rw [h]; trivial
/-- With `only`: the field holds one of the values. -/
theorem StructArray.has_only (t : StructArray) (s : State) (i : Nat) {b : Buffered} {o z : Nat} {is : Ranges} (h : b.only = some (o, z, is)) :
    t.Has s i b ↔ is.has (number (memory s) ((t.at i).base s + BitVec.ofNat 64 o) z).toNat := by
  unfold StructArray.Has; rw [h]

/-- What a proof wants to know about one buffer with the bytes `ys`. If `ys` is empty, nothing is known about the address. -/
structure BufferHere (t : StructArray) (s : State) (i : Nat) (b : Buffered) (ys : List (BitVec 8)) : Prop where
  length : ys.length = t.len s i b
  low : ys ≠ [] → (t.ptr s i b).toNat + ys.length ≤ 2^55
  grant : ys ≠ [] → Access.ReadGrant s (t.ptr s i b) ys.length
  byte : ∀ j (h : j < ys.length), ReadOK s (memory s) (t.ptr s i b + BitVec.ofNat 64 j) 1 ys[j]

theorem ArrayGiven.bufferHere {i : Nat} {b : Buffered} {ys : List (BitVec 8)} (there : (t.at i).base s ≠ 0) (a : ArrayGiven (t.buffer i b) E s ys) : BufferHere t s i b ys := by
  have pl := t.buffer_place i b there
  have c := a.count
  change (if (t.at i).base s = 0 then 0 else t.len s i b) = ys.length at c
  rw [ite_eq_right there] at c
  have far := a.low
  obtain ⟨grant, words⟩ := a.read (Or.inl rfl)
  rw [pl] at far grant words
  have far : (t.ptr s i b).toNat + 1 * ys.length ≤ 2^55 := far
  have grant : Access.ReadGrant s (t.ptr s i b) (1 * ys.length) := grant
  rw [Nat.one_mul] at far grant
  refine ⟨c.symm, fun _ => far, fun _ => grant, fun j hj => ?_⟩
  refine (grant.sub j 1 (by omega)).readOK (V := memory s) (d := ys[j]) ?_
  have w := StoreLoop.Words.get words hj
  rwa [show (t.buffer i b).size * j = j from Nat.one_mul j] at w

/-- BUFFER `k` OF STRUCT `i`: the struct has none, or it is there with these bytes. Which of the two, the memory says. -/
theorem StructsGiven.buffer (g : StructsGiven t E s xs) {i k : Nat} (h : i < xs.length) (hk : k < t.buffers.length) :
    (¬ t.Has s i t.buffers[k] ∧ xs[i].buffers[k]? = some none) ∨ (t.Has s i t.buffers[k] ∧ ∃ ys, xs[i].buffers[k]? = some (some ys) ∧ BufferHere t s i t.buffers[k] ys) := by
  obtain ⟨len, each⟩ := g.buffers i h
  have hb : k < xs[i].buffers.length := by rw [len]; exact hk
  have there : (t.at i).base s ≠ 0 := (g.each i h).some
  have b := each k hk hb
  rw [List.getElem?_eq_getElem hb]
  generalize xs[i].buffers[k] = x at b ⊢
  cases x with
  | none => exact .inl ⟨b, rfl⟩
  | some ys =>
    refine .inr ⟨b.1, ys, rfl, ?_⟩
    rcases b.2 with ⟨rfl, zero⟩ | a
    · exact ⟨Eq.symm zero, fun no => absurd rfl no, fun no => absurd rfl no, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · exact a.bufferHere there
/-- The same where the condition is known to hold, or where there is none (`has_always`). -/
theorem StructsGiven.buffer_there (g : StructsGiven t E s xs) {i k : Nat} (h : i < xs.length) (hk : k < t.buffers.length) (has : t.Has s i t.buffers[k]) :
    ∃ ys, xs[i].buffers[k]? = some (some ys) ∧ BufferHere t s i t.buffers[k] ys :=
  (g.buffer h hk).elim (fun no => absurd has no.1) fun yes => yes.2
theorem StructsGiven.buffer_none (g : StructsGiven t E s xs) {i k : Nat} (h : i < xs.length) (hk : k < t.buffers.length) (no : ¬ t.Has s i t.buffers[k]) : xs[i].buffers[k]? = some none :=
  (g.buffer h hk).elim (fun x => x.2) fun yes => absurd yes.1 no

/-- `n` bytes from byte `j` on, for a wider load. -/
theorem BufferHere.word {i : Nat} {b : Buffered} {ys : List (BitVec 8)} (e : BufferHere t s i b ys) {j n : Nat} (pos : 0 < n) (fit : j + n ≤ ys.length) :
    ReadOK s (memory s) (t.ptr s i b + BitVec.ofNat 64 j) n (Versions.pack (fun x => ys.getD (j + x) 0) n) := by
  have some_ : ys ≠ [] := by rintro rfl; exact absurd fit (by simp; omega)
  refine ((e.grant some_).sub j n fit).readOK (Versions.View.packWord fun x hx => ?_)
  have r := (e.byte (j + x) (by omega)).bytes 0 Nat.one_pos
  rw [BitVec.add_zero] at r
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, r]
  have z : ys[j + x].extractLsb' (8 * 0) 8 = ys[j + x] := BitVec.extractLsb'_eq_self
  rw [z, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- A buffer with at least one byte is one of the areas of the claim. -/
theorem StructsGiven.buffer_area (g : StructsGiven t E s xs) {i k : Nat} (h : i < xs.length) (hk : k < t.buffers.length) {ys : List (BitVec 8)} (there : xs[i].buffers[k]? = some (some ys)) (some_ : ys ≠ []) :
    (⟨false, t.ptr s i t.buffers[k], ys.length⟩ : Area) ∈ t.bufferAreas s xs := by
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_filterMap.mpr ⟨i, List.mem_range.mpr h, ?_⟩⟩
  obtain ⟨y, more, rfl⟩ := List.exists_cons_of_ne_nil some_
  rw [List.getElem?_eq_getElem h, Option.map_some, Option.getD_some, there]
  show some (⟨false, (t.buffer i (t.buffers.getD k ⟨0, (0, 0), none⟩)).place.address s, (y :: more).length⟩ : Area) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, t.buffer_place i _ (g.each i h).some]

/-- An access of `n` bytes from byte `j` on touches only bytes of the areas. `scope`: from the areas of the claim to the `P` of the steps. -/
theorem StructsGiven.buffer_span (g : StructsGiven t E s xs) {i k : Nat} (h : i < xs.length) (hk : k < t.buffers.length) {ys : List (BitVec 8)} (there : xs[i].buffers[k]? = some (some ys))
    (e : BufferHere t s i t.buffers[k] ys) (scope : ∀ a ∈ t.bufferAreas s xs, ∀ q, bytes a.start a.size q → P q) {j n al : Nat} (pos : 0 < n) (fit : j + n ≤ ys.length) (aligned : (t.ptr s i t.buffers[k] + BitVec.ofNat 64 j).toNat % al = 0) :
    SpanAt P (t.ptr s i t.buffers[k] + BitVec.ofNat 64 j) n al := by
  have some_ : ys ≠ [] := by rintro rfl; exact absurd fit (by simp; omega)
  have low := e.low some_
  refine ⟨?_, aligned, fun x hx => scope _ (g.buffer_area h hk there some_) _ ⟨j + x, by show j + x < ys.length; omega, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Two areas at different places of the list lie apart if the first is written and `meet` names no pair with it. -/
theorem ApartAll.written {meet : List (Nat × Nat × Meet)} {front back : List Area} (h : ApartAll meet (front ++ back)) {p : Nat} (hp : p < front.length) (w : front[p].written = true) (none_ : ∀ m ∈ meet, m.1 = p → m.2.1 < front.length)
    {a : Area} (mem : a ∈ back) : Versions.Apart front[p].start front[p].size a.start a.size := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have e1 : (front ++ back)[p]'(by rw [List.length_append]; omega) = front[p] := List.getElem_append_left hp
  have e2 : (front ++ back)[front.length + j]'(by rw [List.length_append]; omega) = back[j] := by simp
  have := h p (front.length + j) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
  rw [e1, e2] at this
  rcases this with ⟨no, _⟩ | yes | ⟨no, _⟩ | no
  · rw [w] at no; cases no
  · exact yes
  · exact absurd (none_ _ no rfl) (by show ¬ front.length + j < front.length; omega)
  · exact absurd (none_ _ no rfl) (by show ¬ front.length + j < front.length; omega)
/-- What a store into an area apart from the buffer leaves: the bytes `j` to `j + n - 1` of the buffer are as before, so a `ReadOK` still holds. -/
theorem BufferHere.after_store {i : Nat} {b : Buffered} {ys : List (BitVec 8)} (e : BufferHere t s i b ys) {q : BitVec 64} {m : Nat} (apart : Versions.Apart q m (t.ptr s i b) ys.length) {V : Bytes} (now : Versions.Effect (memory s) V q m)
    {j n : Nat} (pos : 0 < n) (fit : j + n ≤ ys.length) : ReadOK s V (t.ptr s i b + BitVec.ofNat 64 j) n (Versions.pack (fun x => ys.getD (j + x) 0) n) :=
  ((now.keep apart).slice j n fit).readOK (e.word pos fit)
#print axioms StructsGiven.buffer
#print axioms StructsGiven.buffer_span
#print axioms ApartAll.written
#print axioms BufferHere.after_store
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
