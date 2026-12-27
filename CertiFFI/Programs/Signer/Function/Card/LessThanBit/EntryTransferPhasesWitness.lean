/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferPhases
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMChip
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMStart

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export OSWitness.Contract
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM (stS matched userP bttNotReset el)
set_option autoImplicit false

/-- Same matched model state as the platform and memory witnesses. -/
theorem initial_input :
    MatchesChipFull gb10 stS.regs ∧ ThisInstrA64 stS.regs ∧
      Register.BTypeNext.get stS.regs = 0#2 ∧ stS.regs.PSTATE.EL = 0#2 ∧
      stS.regs.PSTATE.nRW = 0#1 ∧ IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset stS) ∧
      BttNotReset stS.regs ∧ (userSide stS).regs.il = 0#1 :=
  ⟨matched, rfl, rfl, el, by decide +kernel, userP, bttNotReset, by decide +kernel⟩

/-- The initializer is inhabited, but an A64 latch and the same chip
match still permit a nonzero pending type at the same PC. -/
theorem initial_control :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset stS) ∧
    Register.BTypeNext.get (seeReset stS).regs = 0#2 ∧ stS.regs.«__ThisInstrEnc» ≠ .__T16 ∧
    ∃ bad : State, bad.regs._PC = stS.regs._PC ∧ MatchesChipFull gb10 bad.regs ∧
      ThisInstrA64 bad.regs ∧ bad.regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get bad.regs ≠ 0#2 := by
  obtain ⟨m, enc, next, level, width, user, branch, legal⟩ := initial_input
  obtain ⟨run, zero, last⟩ := initial m enc next level width user branch legal
  let bad := { stS with regs := Register.BTypeNext.set 1#2 stS.regs }
  refine ⟨run, zero, last, bad, rfl, ?_, rfl, by decide +kernel, by decide +kernel⟩
  obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := m
  exact ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩

/-- The two different epilogues have actual Sail results at their model inputs. -/
theorem end_inputs :
    (∃ x z u t : State, ExecW x z ∧
      (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧ userEnd u = .ok () t ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16) ∧
    (∃ x z t : State, ExecW x z ∧ userEnd z = .ok () t ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16) := by
  constructor
  · obtain ⟨x, z, u, t, body, ev, done⟩ := EntryA64.retireInput
    exact ⟨x, z, u, t, body, ev, done, (from_end body (.inl ⟨u, ev, done⟩)).2.2⟩
  · obtain ⟨x, z, t, body, done⟩ := EntryA64.earlyInput
    exact ⟨x, z, t, body, done, (from_end body (.inr done)).2.2⟩

/-- Corrupting the encoding cannot be explained by choosing the other epilogue. -/
theorem end_control :
    ∃ x z t bad : State, ExecW x z ∧ userEnd z = .ok () t ∧
      bad = { t with regs := Register.__ThisInstrEnc.set .__T16 t.regs } ∧
      ¬ ((∃ u, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧
        userEnd u = .ok () bad) ∨ userEnd z = .ok () bad) := by
  obtain ⟨x, z, t, body, done⟩ := EntryA64.earlyInput
  exact ⟨x, z, t, _, body, done, rfl, fun h => (from_end body h).2.2.2 rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
