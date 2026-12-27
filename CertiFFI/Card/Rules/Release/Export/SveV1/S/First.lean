/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Retired

open IsaWitness.Std.SveV1.St1bBi (Writes)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std.SveV1.St1bBi
open IsaWitness.Std.SimdLength Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

theorem firstByte {n : Nat} {m : BitVec n} (on : m ≠ 0) :
    let ids := (List.range' 0 n).filter fun i : Nat => Mask.active m 8 i
    ∃ i tail, ids = i :: tail ∧ i < n ∧ Mask.active m 8 i = true ∧
      ∀ j : Nat, j < i → Mask.active m 8 j = false := by
  intro ids
  have mem (j : Nat) : j ∈ ids ↔ j < n ∧ Mask.active m 8 j = true := by
    unfold ids
    rw [← List.range_eq_range', List.mem_filter, List.mem_range]
  cases eq : ids with
  | nil =>
    apply False.elim
    apply on
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have off : Mask.active m 8 i = false := by
      cases active : Mask.active m 8 i with
      | false => rfl
      | true =>
        have h := (mem i).mpr ⟨hi, active⟩
        rw [eq] at h
        cases h
    have bit := storeMaskBit m 1 i (by omega)
    simp only [Nat.one_mul] at bit
    erw [← bit, BitVec.getLsbD_zero]
    exact off
  | cons i tail =>
    obtain ⟨lt, used⟩ := (mem i).mp (by rw [eq]; simp)
    have order : ids.Pairwise (· < ·) := byteOrder _ _
    rw [eq] at order
    refine ⟨i, tail, rfl, lt, used, ?_⟩
    intro j hj
    cases test : Mask.active m 8 j with
    | false => rfl
    | true =>
      have h := (mem j).mpr ⟨by omega, test⟩
      rw [eq] at h
      rcases List.mem_cons.mp h with same | rest
      · omega
      · have := (List.pairwise_cons.mp order).1 _ rest
        omega

theorem Writes.first {x : Fields} {r : Regs} {y t : State}
    (walk : Writes x r y t) (size : width x = 8) :
    let vl := (lengthAt r).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
    let addr := address x.imm4.toInt (lanes x vl) (base x.rn r)
    let src := zValue (zt x) vl r
    ∃ seed, let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
            let call := fun i : Nat => Mem_set (addr i) 1 acc (lowByte src 8 i)
            m ≠ 0 → ∃ i tail u,
              ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m 8 j) = i :: tail ∧
              i < lanes x vl ∧ Mask.active m 8 i = true ∧
              (∀ j : Nat, j < i → Mask.active m 8 j = false) ∧ call i y = .ok () u ∧
              ByteFold (fun j a b => ∃ v, call j a = .ok v b)
                (fun _ _ _ => False) tail u t tail none := by
  intro vl m addr src
  obtain ⟨seed, fold⟩ := walk
  refine ⟨seed, ?_⟩
  intro acc call on
  have count : lanes x vl = Sail.Int.toNatChecked (Int.ediv vl 8) := by
    unfold lanes
    rw [size]
    rfl
  obtain ⟨i, tail, ids, hi, used, before⟩ := firstByte on
  have split : ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m 8 j) =
      i :: tail := by rw [count]; exact ids
  dsimp only at fold
  rw [size] at fold
  erw [split] at fold
  cases fold with
  | next pass rest =>
    obtain ⟨⟨⟩, step⟩ := pass
    exact ⟨i, tail, _, split, count.symm ▸ hi, used, before, step, rest⟩

end CertiFFI.Card.Rules.Std.SveV1.St1bBi
