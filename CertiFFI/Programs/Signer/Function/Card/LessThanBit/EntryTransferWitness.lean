/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open WitnessR
set_option autoImplicit false

/-- Model occupancy at one signer entry. No claim of deployment reachability. -/
theorem run_input :
    stR.regs.PSTATE.EL = 0#2 ∧ stR.regs.PSTATE.nRW = 0#1 ∧
    IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset stR) ∧ BttNotReset stR.regs ∧
    (userSide stR).regs.il = 0#1 ∧ Register.BTypeNext.get (seeReset stR).regs = 0#2 ∧
    stR.regs.«__ThisInstrEnc» ≠ .__T16 :=
  ⟨el_stR, by decide +kernel, LtbSealWitnessR2.userP, LtbSealWitnessR2.bttNotReset,
    (cardEntryU_stR 0).il, LtbSealWitnessR2.btypeNext, by intro h; cases h⟩

/-- A reset branch invalidates the run even with a live legal instruction state. -/
theorem reset_branch :
    ∃ s : State, s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧ (userSide s).regs.il = 0#1 ∧
      ¬ IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s) := by
  let s := { stR with regs := Register.Branchtypetaken.set .BranchType_RESET stR.regs }
  exact ⟨s, el_stR, run_input.2.1, LtbSealWitnessR2.userP,
    (cardEntryU_stR 0).il, fun h => h.hnoReset rfl⟩

/-- A pending next type is invisible to the current branch type and PC. -/
theorem pending_next :
    ∃ s : State, s.regs._PC = stR.regs._PC ∧ s.regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 1#2 ∧
      ∀ base pa pb, ¬ CardEntryS base pa pb s := by
  let s := { stR with regs := Register.BTypeNext.set 1#2 stR.regs }
  refine ⟨s, rfl, by decide +kernel, rfl, fun _ _ _ h => ?_⟩
  have bad : (1#2 : BitVec 2) = 0#2 := h.btypeNext
  cases bad

/-- Even at the same PC and execution width, a stale T16 latch violates B44. -/
theorem stale_encoding :
    ∃ s : State, s.regs._PC = stR.regs._PC ∧ s.regs.PSTATE.nRW = 0#1 ∧
      s.regs.«__ThisInstrEnc» = .__T16 ∧ ∀ base pa pb, ¬ CardEntryS base pa pb s := by
  let s := { stR with regs := Register.__ThisInstrEnc.set .__T16 stR.regs }
  exact ⟨s, rfl, by decide +kernel, rfl, fun _ _ _ h => h.a64 rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
