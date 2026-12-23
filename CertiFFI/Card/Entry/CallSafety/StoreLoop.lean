/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Versions

/-! A processed prefix and the frame of the actual stores. A missing
specification byte requires preservation of the original byte, even when
it was absent. Unprocessed addresses retain their initial values. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes patch)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

structure Progress (V U : Bytes) (dst : BitVec 64) (i : Nat)
    (spec : Nat → Option (BitVec 8)) : Prop where
  written : ∀ j < i, U (dst + BitVec.ofNat 64 j) =
    (spec j).or (V (dst + BitVec.ofNat 64 j))
  effect : Effect V U dst i

variable {V U T : Bytes} {dst src : BitVec 64} {n i k : Nat}
  {spec : Nat → Option (BitVec 8)} {f g : Nat → BitVec 8}

theorem Progress.start : Progress V V dst 0 spec :=
  ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ => rfl⟩

private theorem offset (dst : BitVec 64) {j : Nat} (hj : j < 2 ^ 64) :
    (dst + BitVec.ofNat 64 j - dst).toNat = j := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

theorem Progress.suffix (h : Progress V U dst i spec) (low : dst.toNat + n ≤ 2 ^ 55) :
    SameOn V U (dst + BitVec.ofNat 64 i) (n - i) := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.effect _ (by rw [offset dst (by omega : i+j < 2 ^ 64)]; omega)

theorem Progress.skip (h : Progress V U dst i spec) (size : i+k ≤ 2 ^ 64)
    (gap : ∀ j < k, spec (i+j) = none) : Progress V U dst (i+k) spec := by
  refine ⟨?_, fun q hq => h.effect q (by omega)⟩
  intro j hj
  by_cases hi : j < i
  · exact h.written j hi
  have e := gap (j - i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at e
  rw [e]
  exact h.effect _ (by rw [offset dst (by omega : j < 2 ^ 64)]; omega)

theorem Progress.put (h : Progress V U dst i spec) (size : i+k ≤ 2 ^ 64)
    (frame : Effect U T (dst + BitVec.ofNat 64 i) k)
    (out : View T (dst + BitVec.ofNat 64 i) k g)
    (matchesSpec : ∀ j < k, spec (i+j) = some (g j)) :
    Progress V T dst (i+k) spec := by
  constructor
  · intro j hj
    by_cases hi : j < i
    · refine (frame _ ?_).trans (h.written j hi)
      by_cases empty : k = 0
      · rw [empty]; exact Nat.zero_le _
      rw [← BitVec.sub_sub, BitVec.toNat_sub, offset dst (by omega : j < 2 ^ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    · have e := matchesSpec (j - i) (by omega)
      have v := out (j - i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : i ≤ j)] at v
      rw [Nat.add_sub_of_le (by omega : i ≤ j)] at e
      rw [e]
      exact v
  · intro q hq
    refine (frame q ?_).trans (h.effect q (by omega))
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    omega

theorem Progress.patch (h : Progress V U dst i spec) (size : i+k ≤ 2 ^ 64)
    (g : Nat → BitVec 8) (matchesSpec : ∀ j < k, spec (i+j) = some (g j)) :
    Progress V (Walk.patch U (dst + BitVec.ofNat 64 i) k g) dst (i+k) spec :=
  h.put size (Effect.ofPatch _ _ _ _) (View.ofPatch _ _ _ _ (by omega)) matchesSpec

theorem Progress.view (h : Progress V U dst i (fun j => some (f j))) :
    View U dst i f := fun j hj => h.written j hj

/-- Only the initial source bytes and separation from the entire
destination are needed. In particular no access occurs at length zero. -/
structure Copy (V U : Bytes) (dst src : BitVec 64) (n i : Nat)
    (f : Nat → BitVec 8) : Prop where
  low : dst.toNat + n ≤ 2 ^ 55
  bound : i ≤ n
  apart : Apart dst n src n
  input : View V src n f
  written : Progress V U dst i (fun j => some (f j))

theorem Copy.start (hd : dst.toNat+n ≤ 2 ^ 55) (sep : Apart dst n src n)
    (input : View V src n f) : Copy V V dst src n 0 f :=
  ⟨hd, Nat.zero_le _, sep, input, Progress.start⟩

theorem Copy.prefix (h : Copy V U dst src n i f) : View U dst i f := h.written.view

theorem Copy.effect (h : Copy V U dst src n i f) : Effect V U dst i := h.written.effect

theorem Copy.suffix (h : Copy V U dst src n i f) :
    SameOn V U (dst + BitVec.ofNat 64 i) (n - i) := h.written.suffix h.low

theorem Copy.source (h : Copy V U dst src n i f) : View U src n f :=
  h.input.carry (h.effect.keep (fun j hj => Nat.le_trans h.bound (h.apart j hj)))

theorem Copy.read (h : Copy V U dst src n i f) (hi : i < n) :
    U (src + BitVec.ofNat 64 i) = some (f i) := h.source i hi

theorem Copy.step (h : Copy V U dst src n i f) (hi : i < n)
    (g : Nat → BitVec 8) (eq : g 0 = f i) :
    Copy V (patch U (dst + BitVec.ofNat 64 i) 1 g) dst src n (i+1) f := by
  have := h.low
  refine ⟨h.low, hi, h.apart, h.input, h.written.patch (by omega) g ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  exact congrArg some eq.symm

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
