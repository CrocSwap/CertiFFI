module
public import QOffset
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.LtbSealIrqWitness IsaWitness.Release.Export
namespace TagTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem failed (s : State) (x : BitVec 64) (h : el0ReadPA? s x = none) :
    el0ReadByte? s x = none := by
  unfold el0ReadPA? at h
  unfold el0ReadByte?
  cases hc : cfgAt s x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c =>
    rw [hc] at h
    cases he : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp only [Option.bind_eq_bind, Option.bind_some, he, Option.bind_none]
    | some p => simp [he] at h

theorem postTag (x y : BitVec 64) (he : x.toNat % 2^56 = y.toNat % 2^56) :
    el0ReadByte? stQ x = el0ReadByte? stQ y := by
  have h55 : x.getLsbD 55 = y.getLsbD 55 := by
    have key : ∀ n : Nat, n.testBit 55 = (n % 2 ^ 56).testBit 55 := by
      intro n; rw [Nat.testBit_mod_two_pow]; simp
    rw [BitVec.getLsbD, BitVec.getLsbD, key, he, ← key]
  unfold el0ReadByte?
  rw [SvebViewKeep.cfgAt_sameHalf stQ _ _ h55]
  cases e : cfgAt stQ y with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tagInsensitive c (memOf stQ) _ y x
      (IsaWitness.Std.Translate.Proof.cfgAt_wf e) (stQ_tbi _ _ e) rfl
      (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; exact he.symm))]

theorem seqZero (x : BitVec 64) (h : 352 ≤ x.toNat % 2^56 ∧ x.toNat % 2^56 < 356) :
    el0ReadByte? stQ x = some 0#8 := by
  let i := x.toNat % 2^56
  rw [postTag x (BitVec.ofNat 64 i) (by rw [BitVec.toNat_ofNat]; unfold i; omega),
    el0ReadByte_stQ, (LtbSealWitness.readByte i (by unfold i; omega)).1]
  simp [LtbSealWitness.pageByte, show ¬ (i < 16) by unfold i; omega,
    show ¬ (i < 268) by unfold i; omega]

theorem frame (x : BitVec 64) :
    el0ReadByte? qPre x =
      if 352 ≤ x.toNat % 2^56 ∧ x.toNat % 2^56 < 356 then some 255#8
      else el0ReadByte? stQ x := by
  cases hp : el0ReadPA? stQ x with
  | none =>
    rw [failed _ _ ((paEq x).trans hp), failed _ _ hp]
    split
    · rename_i hx
      have := (seqZero x hx).symm.trans (failed _ _ hp)
      cases this
    · rfl
  | some pa =>
    obtain ⟨he, bound⟩ := offsetBound hp
    have ram := (LtbSealWitness.backed pa (.inr (by omega))).2
    rw [IsaWitness.Release.L6.L4B.el0ReadByte_of_pa dis ((paEq x).trans hp) ram,
      IsaWitness.Release.L6.L4B.el0ReadByte_of_pa readDescDisjoint hp ram, phys]
    split <;> split <;> first | rfl | omega
