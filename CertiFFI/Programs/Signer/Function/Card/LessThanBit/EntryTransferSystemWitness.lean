/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferPhasesWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChipExample
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformWalkExample
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMemExample
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false
set_option maxRecDepth 30000

/-- Joint B2 and L41 projections at one matched model state. Both object
addresses are zero. This supplies neither a launch nor a deployment window. -/
theorem initialized_system :
    CardEntryS 0x80#64 0#64 0#64 stS ∧ ResidentX 0x80#64 0#64 0#64 stS ∧
      SysCfgR stS ∧ SysCfgM stS := by
  obtain ⟨pe, cpu, sve, fw, counts, -⟩ := EntryPlatform.chipExample
  obtain ⟨_, _, fetch, hscope, -⟩ := cfg0
  obtain ⟨_, last, next, _, width, _, branch, legal⟩ := initial_input
  have controls : IsaWitness.Release.EntryScopeFields stS := by constructor <;> decide +kernel
  have entry : CardEntryS 0x80#64 0#64 0#64 stS :=
    at_initial pe cpu sve fw counts (by decide +kernel) tge irq
      (by decide +kernel) (by decide +kernel) (by decide +kernel) controls fetch hscope
      emu (by decide +kernel) last next width branch legal (by rw [seeReset_stS]; exact maintained)
      rdd_stM leafObj_stM leafObj_stM (EntryPlatform.WalkExample.walks _)
  exact ⟨entry, residentX_stM, ContractRepack.sysCfg_of_cardEntryS _ _ _ _ entry⟩

/-- A pending type blocks SysCfgR and CardEntryS even with the matched chip, A64
latch, current BTYPE and PC of the example. -/
theorem pending_system :
    ∃ bad : State, bad.regs._PC = stS.regs._PC ∧
      IsaWitness.Chip.MatchesChipFull IsaWitness.Chip.GB10.gb10 bad.regs ∧
      IsaWitness.Std.UserView.ThisInstrA64 bad.regs ∧ bad.regs.PSTATE.BTYPE = 0#2 ∧
      ¬ SysCfgR bad ∧ ¬ CardEntryS 0x80#64 0#64 0#64 bad := by
  obtain ⟨_, _, _, bad, pc, m, last, bt, pending⟩ := initial_control
  exact ⟨bad, pc, m, last, bt, fun h => pending h.btypeNext, fun h => pending h.btypeNext⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
