/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LibraryC
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand

/-! The new contracts ask no more of a library than the published ones, and what they give is what a reader expects. -/
open IsaWitness.Release.Export.KitMem (InFootX)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- `d` asks no more of the library than `c`: a function that keeps `c` keeps `d`. -/
structure Weaker (c d : Contract) : Prop where
  owes : ∀ {room E v}, d.Owes room E v → c.Owes room E v
  changes : ∀ {v q}, c.Changes v q → d.Changes v q
  gives : ∀ {v t}, c.Gives v t → d.Gives v t

theorem AssumedAt.weaken {c d : Contract} (w : Weaker c d) {E : Env} {room : Nat} {s : State} {target : BitVec 64} {sites : List (BitVec 64)}
    (h : AssumedAt c E room s target sites) : AssumedAt d E room s target sites :=
  ⟨h.1, fun pc mem v enters supplied owes =>
    let ⟨n, t, back, way, b⟩ := h.2 pc mem v enters supplied (w.owes owes)
    ⟨n, t, back, way, ⟨b.ready, b.walk, b.sp, b.saved, b.float, fun q u no st => b.same q u (fun yes => no (w.changes yes)) st, w.gives b.gives⟩⟩⟩

theorem memcpy_weaker (L : Bytes) : Weaker Library.memcpy (memcpy L) where
  owes := fun ⟨⟨⟨xs, len, src⟩, dst⟩, apart⟩ => ⟨⟨xs, src.area, len⟩, dst.space, apart⟩
  changes := Or.inl
  gives := id
theorem memset_weaker (L : Bytes) : Weaker Library.memset (memset L) where
  owes := fun dst => dst.space
  changes := Or.inl
  gives := id
theorem memcmp_weaker (L : Bytes) : Weaker Library.memcmp (memcmp L) where
  owes := fun ⟨xs, ys, n, m, a, b⟩ => ⟨xs, ys, a.area, b.area, n, m⟩
  changes := False.elim
  gives := id
/-- A memmove may stand where a memcpy is asked for, not the other way round. -/
theorem memcpy_of_memmove (L : Bytes) : Weaker (memmove L) (memcpy L) := ⟨fun h => h.1, id, id⟩

/-- What the caller owes to strlen fixes the string: there is only one. -/
theorem string_one {v : State} {p : BitVec 64} {xs ys : List (BitVec 8)} (nx : NoZero xs) (ny : NoZero ys)
    (a : Area 0 v p (xs ++ [0#8])) (b : Area 0 v p (ys ++ [0#8])) : xs = ys := by
  have at_ : ∀ i (h : i < (xs ++ [0#8]).length) (k : i < (ys ++ [0#8]).length), (xs ++ [0#8])[i] = (ys ++ [0#8])[i] :=
    fun i h k => Option.some.inj ((a.byte h).symm.trans (b.byte k))
  have short : ∀ {us ws : List (BitVec 8)}, NoZero ws → (∀ i (h : i < (us ++ [0#8]).length) (k : i < (ws ++ [0#8]).length), (us ++ [0#8])[i] = (ws ++ [0#8])[i]) →
      ¬ us.length < ws.length := by
    intro us ws nw same lt
    have e := same us.length (by simp) (by simp; omega)
    rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left lt] at e
    simp only [Nat.sub_self, List.getElem_cons_zero] at e
    exact nw _ (List.getElem_mem lt) e.symm
  have len : xs.length = ys.length := by
    have h1 := short (us := xs) ny at_
    have h2 := short (us := ys) nx fun i h k => (at_ i k h).symm
    omega
  apply List.ext_getElem len
  intro i h k
  have e := at_ i (by simp; omega) (by simp; omega)
  rwa [List.getElem_append_left h, List.getElem_append_left k] at e

/-- strchr finds a byte `c` with no `c` in front of it. -/
theorem firstAt_some {p : BitVec 64} {c : BitVec 8} {xs : List (BitVec 8)} {i : Nat} (h : i < xs.length) (here : xs[i] = c)
    (none : ∀ j (k : j < i), xs[j] ≠ c) : firstAt p c xs = p + BitVec.ofNat 64 i := by
  have e : xs.findIdx? (· == c) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨h, by simp [here], fun j k => by simpa using none j k⟩
  simp [firstAt, e]
theorem firstAt_none {p : BitVec 64} {c : BitVec 8} {xs : List (BitVec 8)} (h : c ∉ xs) : firstAt p c xs = 0#64 := by
  have e : xs.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x m
    simp only [beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact h m
  simp [firstAt, e]
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
