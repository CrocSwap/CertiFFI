/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealScanControl

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan
open IsaWitness.Std.UserView.Abi

/-- A zero run still requires every byte to be present. -/
theorem zero_run {v : View} {p : VA} {n : Nat}
    (bound : p.toNat + n ≤ 2 ^ 64)
    (hz : ∀ a : VA, p.toNat ≤ a.toNat → a.toNat < p.toNat + n → v.mem a = some 0) :
    readLE v p n = some 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [readLE, hz p (by omega) (by omega)]
      rfl
    have ha : (addr p 1).toNat = p.toNat + 1 := by
      simp [addr, BitVec.toNat_add]
      omega
    have hr := ih (p := addr p 1) (by omega) (fun a hl hu => hz a (by omega) (by omega))
    rw [readLE, hz p (by omega) (by omega), hr]
    rfl

theorem root_iff {v : View} {L : CertiFFI.Programs.Signer.Function.Card.LessThanBit.AllocLayout}
    {tls p : VA} (root : read64 v L.pageMap = some p) (nz : p ≠ 0) :
    check L v tls = true ↔
      (∀ i, i < L.l1Len → ∃ w, read64 v (addr p (8 * i)) = some w ∧
        (w ≠ 0 → ∀ j, j < L.l2Len → ∃ q, read64 v (addr w (8 * j)) = some q ∧
          (q ≠ 0 → read64 v q = some tls))) ∧
      ∀ a ∈ L.abandoned, read64 v a = some 0 := by
  simp only [check, tables, root, Option.any_some, Bool.and_eq_true, bne_iff_ne,
    owners, table_iff, beq_iff_eq, List.all_eq_true]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨nz, h.1⟩, h.2⟩⟩

namespace Control
private theorem zeros {p : VA}
    (h : (0x100000008 ≤ p.toNat ∧ p.toNat < 0x100400000) ∨
      (0x200000008 ≤ p.toNat ∧ p.toNat < 0x200010000) ∨
      (Facts.mi.processHeapMain ≤ p.toNat ∧ p.toNat + 8 ≤ SealFacts.maxAddressOff)) :
    read64 full p = some 0 := by
  unfold Facts.mi.processHeapMain SealFacts.maxAddressOff at h
  unfold read64
  rw [zero_run (by omega) (by
    intro a lo hi
    have hroot : a.toNat ≠ Facts.miPageMapOff + 4 := by unfold Facts.miPageMapOff; omega
    have hwidth : a.toNat ≠ SealFacts.maxAddressOff + 6 := by unfold SealFacts.maxAddressOff; omega
    simp only [full, ite_eq_right hroot, ite_eq_right hwidth]
    simp (disch := omega) only [ite_eq_right]
    )]
  rfl

/-- Synthetic ABI view with one live path through the full pinned dimensions.
The width read, all null slots, owner and all counters use the very same view. -/
theorem full_control (r : LaunchRecord) (base : r.base = 0) :
    ∃ v : View,
      read64 v (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
        some (BitVec.ofNat 64 (2 ^ SealFacts.maxBits)) ∧
      check (layout r SealFacts.maxBits) v 8 = true ∧
      check (layout r SealFacts.maxBits) v 9 = false := by
  have root : read64 full (layout r SealFacts.maxBits).pageMap = some 0x100000000 := by
    rw [(layout_fields _ _).1, base]
    decide +kernel
  have nz : (0x100000000 : VA) ≠ 0 := by decide
  refine ⟨full, ?_, (root_iff root nz).mpr ?_, Bool.eq_false_iff.mpr ?_⟩
  · rw [base]; decide +kernel
  · constructor
    · intro i hi
      by_cases h : i = 0
      · subst i
        refine ⟨0x200000000, by decide +kernel, ?_⟩
        intro _ j hj
        by_cases hj0 : j = 0
        · subst j
          exact ⟨0x300000000, by decide +kernel, fun _ => by decide +kernel⟩
        refine ⟨0, zeros (.inr (.inl ?_)), fun hn => False.elim (hn rfl)⟩
        change j < 8192 at hj
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      refine ⟨0, zeros (.inl ?_), fun hn => False.elim (hn rfl)⟩
      change i < 524288 at hi
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro a ha
      rw [(layout_fields _ _).2.2.2.1, base] at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have hi' := List.mem_range.mp hi
      change i < 61 at hi'
      apply zeros
      right; right
      simp [Facts.mi.processHeapMain, SealFacts.counterOff, SealFacts.stride,
        SealFacts.maxAddressOff, BitVec.toNat_ofNat]
      omega
  · intro bad
    obtain ⟨w, hw, hnext⟩ := ((root_iff root nz).mp bad).1 0 (by change 0 < 524288; decide)
    have wval : w = 0x200000000 := Option.some.inj (hw.symm.trans (by decide +kernel))
    subst w
    obtain ⟨q, hq, ho⟩ := hnext (by decide) 0 (by change 0 < 8192; decide)
    have qval : q = 0x300000000 := Option.some.inj (hq.symm.trans (by decide +kernel))
    subst q
    exact (by decide +kernel : read64 full 0x300000000 ≠ some 9) (ho (by decide))

end Control
end CertiFFI.Programs.Signer.Runtime.T3.Scan
