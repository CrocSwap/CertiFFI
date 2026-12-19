/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChip
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMChip
import IsaWitness.Chip.Interface.DeploymentProfile

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
set_option autoImplicit false
set_option maxRecDepth 30000

/-- A synthetic joint instance of the input and conclusion at one state.
This does not supply the PE or controls of a deployment. -/
theorem chipExample :
    ∃ pe : Fin gb10.peCount, CoreMatches (gb10.core pe) stS.regs ∧
      Register.__max_implemented_sveveclen.get stS.regs = 128 ∧
      EntryFirmware stS.regs ∧ CensusReady stS.regs ∧ ChipConfAt stS := by
  obtain ⟨⟨pe, cpu⟩, sve⟩ := (matchesChipFull_iff stS.regs).mp matched
  have fw : EntryFirmware stS.regs := by constructor <;> decide +kernel
  exact ⟨pe, cpu, sve, fw, census, chipAt (s := stS) pe cpu sve fw census⟩

/-- The same register file fails the MIDR test on an X925 PE. -/
theorem wrongPe : ¬ CoreMatches (gb10.core ⟨5, by decide⟩) stS.regs := by
  intro h
  have bad : ¬ (RegisterBits.mk (0xffffffffffffffff#64) midrX925).holds
      (Register.MIDR_EL1.get stS.regs) := by
    unfold RegisterBits.holds
    decide +kernel
  exact bad (h.1 _ rfl)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
