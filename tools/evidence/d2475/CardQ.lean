module
public import CertiFFI.Generic.Card.LessThanBit.Generic
public import CertiFFI.Generic.Card.LessThanBit.TrustV
public import IsaWitness.Release.Export.LtbSealIrqWitness
/-!
# The card's entry facts at `stQ` (D2475, reviewer-2)

`CardEntryS 0x80 0 0 stQ` and `ResidentX 0x80 0 0 stQ`: the `stS` proofs (`LessThanBit.Witness`)
transported to the IRQ-pending state through `LtbSealIrqWitness`'s facts.
-/
@[expose] public noncomputable section
open IsaWitness.Std CertiFFI.Generic.Card.LessThanBit
namespace TagTest
set_option autoImplicit false
open IsaWitness.Release.Export

private theorem objVA (i : Nat) (_hi : i < 32) :
    BitVec.ofNat 64 0 + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0 + 8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem codeVA (j : Nat) (_hj : j < 140) :
    0x80#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The system-side entry facts at `stQ`.** -/
theorem cardEntryS_stQ : CardEntryS 0x80#64 0#64 0#64 LtbSealIrqWitness.stQ where
  rdd := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.readDescDisjoint
  leafA := fun i hi _ => by
    rw [LtbSealIrqWitness.seeReset_stQ, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      objVA i hi]
    exact LtbSealIrqWitness.normalLeaf _ (by omega)
  leafB := fun i hi _ => by
    rw [LtbSealIrqWitness.seeReset_stQ, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      objVA i hi]
    exact LtbSealIrqWitness.normalLeaf _ (by omega)
  walks := by
    rw [LtbSealIrqWitness.seeReset_stQ]
    intro j _ c hc
    exact LtbSealIrqWitness.readsBacked _ c hc _
  host := by
    rw [LtbSealIrqWitness.seeReset_stQ]; unfold HostCfg
    exact ⟨LtbSealIrqWitness.regime, LtbSealIrqWitness.tge, LtbSealIrqWitness.irq⟩
  chip := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.chip
  os := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.maintained
  feat := ⟨by decide +kernel, by decide +kernel⟩
  run := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.entryRun
  cfgScope := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.cfgScope
  emu := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.emu
  user := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.userP
  cfg0 := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.cfg0
  btypeNext := by rw [LtbSealIrqWitness.seeReset_stQ]; exact LtbSealIrqWitness.btypeNext
  featOff := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  tlb := by decide +kernel
  a64 := by intro h; cases h

/-- **Residency at `stQ`.** -/
theorem residentX_stQ : ResidentX 0x80#64 0#64 0#64 LtbSealIrqWitness.stQ := by
  refine ⟨?_, fun j hj => ?_⟩
  · rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · rw [codeVA j hj, (LtbSealIrqWitness.readByte _ (by omega)).1]; rfl
    · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, objVA i hi,
        (LtbSealIrqWitness.readByte _ (by omega)).1]; rfl
    · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, objVA i hi,
        (LtbSealIrqWitness.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (LtbSealIrqWitness.readByte _ (by omega)).2

end TagTest
