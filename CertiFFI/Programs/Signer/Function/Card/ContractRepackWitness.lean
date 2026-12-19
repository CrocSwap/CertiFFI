/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractRepackWitness

D2049 (reviewer-2, C2): the hypotheses of `cardEntryS_of_contract` hold together at a real card
entry state: at surge's realistic signer entry `stR` (base `lbW cardOff + (imgR cardOff).entry`
for every card offset `cardOff`, objects at
`0`), `SysCfgR`, `SysCfgM` and the card window's `RangeOK` (read set `cardRd 0 0`, fetch set
`cardRx base`, no write set). `SysCfgR`/`SysCfgM` come from `cardEntryS_stR` by
`sysCfg_of_cardEntryS`; the ranges from the witness page facts (`normalLeaf`, `readsBacked`,
`readByte`).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractRepack
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open CertiFFI.Programs.Signer.Function.Deploy

private theorem objVA' (i : Nat) (_hi : i < 32) :
    (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem codeVA' (j : Nat) (_hj : j < 140) :
    0x80#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **D2049 witness (C2).** The premises of `cardEntryS_of_contract` hold together at the real
card entry `stR`. -/
theorem cardEntryS_of_contract_witness (cardOff : Nat) :
    SysCfgR stR ∧ SysCfgM stR ∧
      RangeOK (cardRd 0#64 0#64)
        (cardRx (lbW cardOff + BitVec.ofNat 64 (imgR cardOff).entry)) (fun _ => False) stR := by
  obtain ⟨hR, hM⟩ := sysCfg_of_cardEntryS _ _ _ _ (cardEntryS_stR cardOff)
  refine ⟨hR, hM, ?_⟩
  rw [show lbW cardOff + BitVec.ofNat 64 (imgR cardOff).entry = 0x80#64 from base_80 cardOff]
  refine ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩
  · rintro va ((⟨i, hi, rfl | rfl⟩) | ⟨j, hj, rfl⟩ | h) _
    · rw [LtbSealWitnessR2.seeReset_stS, objVA' i hi]
      exact LtbSealWitnessR2.normalLeaf _ (by omega)
    · rw [LtbSealWitnessR2.seeReset_stS, objVA' i hi]
      exact LtbSealWitnessR2.normalLeaf _ (by omega)
    · rw [LtbSealWitnessR2.seeReset_stS, codeVA' j hj]
      exact LtbSealWitnessR2.normalLeaf _ (by omega)
    · exact h.elim
  · rw [LtbSealWitnessR2.seeReset_stS]
    intro va _ c hc
    exact LtbSealWitnessR2.readsBacked _ c hc _
  · rintro va ((⟨i, hi, rfl | rfl⟩) | ⟨j, hj, rfl⟩ | h)
    · rw [objVA' i hi, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [objVA' i hi, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [codeVA' j hj, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · exact h.elim
  · rintro va ⟨j, hj, rfl⟩
    rw [codeVA' j hj]
    exact (LtbSealWitnessR2.readByte _ (by omega)).2

end CertiFFI.Programs.Signer.Function.Card.ContractRepack
