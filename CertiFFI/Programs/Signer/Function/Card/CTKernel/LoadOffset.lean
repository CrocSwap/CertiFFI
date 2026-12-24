/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedPlan

/-! Facts about code addresses at every load address. `Offset v k` says that `v` lies `k` bytes after the start
of the code. Lean finds `k`, and the kernel compares distances, which do not depend on the load address. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem smallRows : symbols.all (fun row => decide (row.off < 2^23)) = true := by decide +kernel

theorem locate_small (t : Listing.Text) : locate t < 2^23 := by
  unfold locate
  cases h : symbols.find? fun row => row.text.entry == t.entry && row.text.count == t.count with
  | none => decide
  | some row => exact of_decide_eq_true (List.all_eq_true.mp smallRows row (List.mem_of_find?_eq_some h))

variable [L : Load]

theorem origin_nat (t : Listing.Text) :
    (base t + t.entry).toNat = L.origin + locate t := by
  unfold base
  rw [BitVec.sub_add_cancel]
  exact Load.toNat_at (locate_small t)

theorem textLow (t : Listing.Text) (h : decide (t.count ≤ 2^20) = true) :
    (base t + t.entry).toNat + 4 * t.count ≤ 2^55 := by
  rw [origin_nat]
  have := of_decide_eq_true h
  have := locate_small t
  have := L.origin_low
  omega

theorem textApart (t u : Listing.Text)
    (h : decide (locate t + 4 * t.count ≤ locate u ∨ locate u + 4 * u.count ≤ locate t) = true) :
    (base t + t.entry).toNat + 4 * t.count ≤ (base u + u.entry).toNat ∨
      (base u + u.entry).toNat + 4 * u.count ≤ (base t + t.entry).toNat := by
  rw [origin_nat, origin_nat]
  have := of_decide_eq_true h
  omega

/-- Two listings of one object file have the same base. -/
theorem baseSame (t u : Listing.Text)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry = BitVec.ofNat 64 (locate u) - u.entry) = true) :
    base t = base u := by
  have h := of_decide_eq_true h
  have e (x : Listing.Text) : base x = Load.textAt + (BitVec.ofNat 64 (locate x) - x.entry) := by
    unfold base
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  rw [e, e, h]

/-- `v` lies `k` bytes after the start of the code. -/
class Offset (v : BitVec 64) (k : outParam Nat) : Prop where
  eq : v = Load.textAt + BitVec.ofNat 64 k

instance (t : Listing.Text) (e : BitVec 64) : Offset (base t + e) (locate t + (e - t.entry).toNat) := ⟨by
  unfold base
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize BitVec.ofNat 64 (locate t) = a
  generalize Load.textAt = b
  bv_omega⟩

instance {v : BitVec 64} {k n : Nat} [h : Offset v k] : Offset (v + BitVec.ofNat 64 n) (k + n) :=
  ⟨by rw [h.eq, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

section
variable {v w : BitVec 64} {i j n : Nat}

theorem Offset.nat [h : Offset v i] (small : i < 2^23) : v.toNat = L.origin + i := by
  rw [h.eq, Load.toNat_at small]

theorem Offset.low [h : Offset v i] (small : decide (i < 2^23) = true) : v.toNat < 2^55 := by
  rw [h.eq]; exact Load.low55 (of_decide_eq_true small)

theorem Offset.low4 [h : Offset v i] (small : i < 2^23) : v.toNat + 4 ≤ 2^55 := by
  rw [h.nat small]
  have := L.origin_low
  omega

theorem Offset.same [h : Offset v i] [g : Offset w j] (e : decide (BitVec.ofNat 64 i = BitVec.ofNat 64 j) = true) :
    v = w := by rw [h.eq, g.eq, of_decide_eq_true e]

theorem Offset.ne [h : Offset v i] [g : Offset w j]
    (e : decide (¬ BitVec.ofNat 64 i = BitVec.ofNat 64 j) = true) : v ≠ w := by
  rw [h.eq, g.eq]
  intro eq
  exact of_decide_eq_true e ((BitVec.add_right_inj _).mp eq)

theorem Offset.apart (t : Listing.Text) [h : Offset v i] (small : i < 2^23)
    (e : locate t + 4 * t.count ≤ i ∨ i + 4 ≤ locate t) :
    (base t + t.entry).toNat + 4 * t.count ≤ v.toNat ∨ v.toNat + 4 ≤ (base t + t.entry).toNat := by
  rw [origin_nat, h.nat small]
  omega
end

/-- All instructions of a listing before its return have another address than the return. -/
theorem siteNe (t : Listing.Text) (n : Nat) (h : decide (n < 2^20) = true) :
    ∀ j : Fin n, base t + t.entry + BitVec.ofNat 64 (4 * j.val) ≠ base t + t.entry + BitVec.ofNat 64 (4 * n) := by
  intro j eq
  have small := of_decide_eq_true h
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  have := j.isLt
  omega

open CT0Recorded in
/-- The ranges of all listings are apart, compared by their distances. -/
def rangesAt : List Listing.Text → Bool
  | [] => true
  | t::ts => decide (t.count ≤ 2^20) &&
      ts.all (fun u => decide (locate t + 4 * t.count ≤ locate u ∨ locate u + 4 * u.count ≤ locate t)) &&
      rangesAt ts

open CT0Recorded in
theorem ranges_of (ts : List Listing.Text) (h : rangesAt ts = true) : ranges base ts = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [rangesAt, Bool.and_eq_true] at h
    simp only [ranges, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true ?_, ?_⟩, ih h.2⟩
    · exact Nat.le_trans (textLow t h.1.1) (by decide)
    · rw [List.all_eq_true]
      intro u hu
      exact decide_eq_true (textApart t u (List.all_eq_true.mp h.1.2 u hu))

/-! The same facts for instructions of a listing, with branches of every width. -/
theorem branchAt {n : Nat} (t u : Listing.Text) (k j : Nat) (imm : BitVec n)
    (h : decide (Table.destination (BitVec.ofNat 64 (locate t + k)) imm = BitVec.ofNat 64 (locate u + j)) = true) :
    Table.destination (base t + t.entry + BitVec.ofNat 64 k) imm = base u + u.entry + BitVec.ofNat 64 j := by
  have h := of_decide_eq_true h
  unfold Table.destination at *
  rw [site, site, BitVec.add_assoc, h]

theorem branchLow {n : Nat} (t : Listing.Text) (k : Nat) (imm : BitVec n)
    (h : decide ((Table.destination (BitVec.ofNat 64 (locate t + k)) imm).toNat < 2^23) = true) :
    (Table.destination (base t + t.entry + BitVec.ofNat 64 k) imm).toNat < 2^55 := by
  have h := of_decide_eq_true h
  have e : Table.destination (base t + t.entry + BitVec.ofNat 64 k) imm =
      Load.textAt + BitVec.ofNat 64 (Table.destination (BitVec.ofNat 64 (locate t + k)) imm).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    unfold Table.destination
    rw [site, BitVec.add_assoc]
  rw [e]
  exact Load.low55 h

theorem stepAt (t : Listing.Text) (k j : Nat) (h : decide (k + 4 = j) = true) :
    base t + t.entry + BitVec.ofNat 64 k + 4#64 = base t + t.entry + BitVec.ofNat 64 j := by
  rw [← of_decide_eq_true h, BitVec.ofNat_add, BitVec.add_assoc _ (BitVec.ofNat 64 k)]

theorem stepLow (t : Listing.Text) (k : Nat) (h : decide (locate t + (k + 4) < 2^23) = true) :
    (base t + t.entry + BitVec.ofNat 64 k + 4#64).toNat < 2^55 := by
  rw [stepAt t k (k + 4) (decide_eq_true rfl)]
  exact siteLow t (k + 4) h

/-! The tactic first looks at the shape of a goal, and then compares each address with an instruction. -/
theorem branchLow_of {n : Nat} {v : BitVec 64} {imm : BitVec n} (t : Listing.Text) (k : Nat)
    (e : v = base t + t.entry + BitVec.ofNat 64 k)
    (h : decide ((Table.destination (BitVec.ofNat 64 (locate t + k)) imm).toNat < 2^23) = true) :
    (Table.destination v imm).toNat < 2^55 := by rw [e]; exact branchLow t k imm h

theorem stepLow_of {v : BitVec 64} (t : Listing.Text) (k : Nat)
    (e : v = base t + t.entry + BitVec.ofNat 64 k) (h : decide (locate t + (k + 4) < 2^23) = true) :
    (v + 4#64).toNat < 2^55 := by rw [e]; exact stepLow t k h

theorem siteLow_of {v : BitVec 64} (t : Listing.Text) (k : Nat)
    (e : v = base t + t.entry + BitVec.ofNat 64 k) (h : decide (locate t + k < 2^23) = true) :
    v.toNat < 2^55 := by rw [e]; exact siteLow t k h

theorem branchAt_of {n : Nat} {v w : BitVec 64} {imm : BitVec n} (t u : Listing.Text) (k j : Nat)
    (e : v = base t + t.entry + BitVec.ofNat 64 k) (f : w = base u + u.entry + BitVec.ofNat 64 j)
    (h : decide (Table.destination (BitVec.ofNat 64 (locate t + k)) imm = BitVec.ofNat 64 (locate u + j)) = true) :
    Table.destination v imm = w := by rw [e, f]; exact branchAt t u k j imm h

theorem stepAt_of {v w : BitVec 64} (t : Listing.Text) (k j : Nat)
    (e : v = base t + t.entry + BitVec.ofNat 64 k) (f : w = base t + t.entry + BitVec.ofNat 64 j)
    (h : decide (k + 4 = j) = true) : v + 4#64 = w := by rw [e, f]; exact stepAt t k j h

/-- Decide a fact about code addresses by the distances. -/
macro "by_distance" : tactic => `(tactic| first
  | (with_reducible refine ranges_of _ ?_); decide +kernel
  | (with_reducible refine Offset.low ?_); decide +kernel
  | (with_reducible refine Offset.ne ?_); decide +kernel
  | (with_reducible refine Offset.same ?_); decide +kernel
  | (with_reducible refine baseSame _ _ ?_); decide +kernel
  | (with_reducible apply branchLow_of); exact rfl; decide +kernel
  | (with_reducible apply stepLow_of); exact rfl; decide +kernel
  | (with_reducible apply siteLow_of); exact rfl; decide +kernel
  | (with_reducible apply branchAt_of); exact rfl; exact rfl; decide +kernel
  | (with_reducible apply stepAt_of); exact rfl; exact rfl; decide +kernel
  | exact siteNe _ _ (by decide +kernel))

/-- A closed fact is evaluated. A fact about code addresses is decided by the distances. -/
macro "by_address" : tactic => `(tactic| first | decide +kernel | by_distance)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
