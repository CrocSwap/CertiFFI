module
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.LtbSealIrqWitness
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainReadOnly
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate

/-- **The TBI bridge.** At a state whose EL0 configurations all ignore the top byte, an EL0 read
sees the same byte at `va` and its `+2^56` alias. -/
private theorem alias_mod (va : BitVec 64) :
    (va + 0x0100000000000000#64).toNat % 2 ^ 56 = va.toNat % 2 ^ 56 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 20000 in
theorem el0ReadByte_alias (s : State)
    (hT : ∀ x c, cfgAt s x = some c → c.tbi = true) (va : BitVec 64) :
    el0ReadByte? s (va + 0x0100000000000000#64) = el0ReadByte? s va := by
  have h55 : (va + 0x0100000000000000#64).getLsbD 55 = va.getLsbD 55 := by
    have key : ∀ n : Nat, n.testBit 55 = (n % 2 ^ 56).testBit 55 := by
      intro n; rw [Nat.testBit_mod_two_pow]; simp
    rw [BitVec.getLsbD, BitVec.getLsbD, key, alias_mod, ← key]
  have hc := IsaWitness.Release.Export.SvebViewKeep.cfgAt_sameHalf s _ _ h55
  unfold el0ReadByte?
  rw [hc]
  cases e : cfgAt s va with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tagInsensitive c (memOf s) _ va (va + 0x0100000000000000#64)
      (IsaWitness.Std.Translate.Proof.cfgAt_wf e) (hT _ _ e) rfl
      (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; exact (alias_mod va).symm))]

set_option maxHeartbeats 1800000 in
/-- `stQ`'s two EL0 configurations (both VA halves) have TBI. -/
theorem stQ_tbi : ∀ x c, cfgAt IsaWitness.Release.Export.LtbSealIrqWitness.stQ x = some c →
    c.tbi = true := by
  have b : ((cfgAt IsaWitness.Release.Export.LtbSealIrqWitness.stQ 0#64).all (·.tbi) &&
      (cfgAt IsaWitness.Release.Export.LtbSealIrqWitness.stQ 0xFFFF000000000000#64).all
        (·.tbi)) = true := by decide +kernel
  intro x c hc
  rcases IsaWitness.ModelIface.Arch.L3A.Chain.halves
      IsaWitness.Release.Export.LtbSealIrqWitness.stQ x
    with h | h <;> rw [h] at hc <;> rw [hc] at b <;>
      simp only [Option.all_some, Bool.and_eq_true] at b
  · exact b.1
  · exact b.2

theorem stQ_alias (va : BitVec 64) :
    el0ReadByte? IsaWitness.Release.Export.LtbSealIrqWitness.stQ (va + 0x0100000000000000#64) =
      el0ReadByte? IsaWitness.Release.Export.LtbSealIrqWitness.stQ va :=
  el0ReadByte_alias _ stQ_tbi va

