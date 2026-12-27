/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Bridge.Release.EntryPhases

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export OSWitness.Contract
set_option autoImplicit false

/-- No predecessor at this boundary. The live IL and width facts are local to s.
The instruction latch and pending type each need independent initialization. -/
theorem initial {s : State} (matched : MatchesChipFull gb10 s.regs)
    (last : ThisInstrA64 s.regs) (pending : Register.BTypeNext.get s.regs = 0#2)
    (el : s.regs.PSTATE.EL = 0#2) (width : s.regs.PSTATE.nRW = 0#1)
    (user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)) (branch : BttNotReset s.regs)
    (legal : (userSide s).regs.il = 0#1) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s) ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2 ∧ s.regs.«__ThisInstrEnc» ≠ .__T16 :=
  ⟨(run_iff el width user).mpr ⟨branch, legal⟩, pending, (EntryA64.initialized s matched last).2.2⟩

/-- Combine the actual epilogue with the execution body. Both retirement and
the early EL0 end establish the branch and encoding fields used by the signer.
This does not cover a poll taking an interrupt or a higher-EL return. -/
theorem from_end {x z t : State} (body : ExecW x z)
    (finish : (∃ u, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧
      userEnd u = .ok () t) ∨ userEnd z = .ok () t) :
    t.regs.PSTATE.EL = 0#2 ∧ BttNotReset t.regs ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16 := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  rcases finish with ⟨u, event, done⟩ | done
  · obtain ⟨v, w, ev, endw, kept, level⟩ := SveV1.finishRetired body.1
    have eq : EStateM.Result.ok () v = .ok () u := ev.symm.trans event
    cases eq
    have eq' : EStateM.Result.ok () w = .ok () t := endw.symm.trans done
    cases eq'
    exact ⟨level, kept, BtypeNextCycle.userEnd_ok_btypeNext (t := t) done,
      (EntryA64.afterRetire body event done).2⟩
  · obtain ⟨hSR, hNS⟩ := body.1
    have ep : StepInt.CycleEpilogueReady z := by
      refine (cycleEpilogueReady_iff z).2 ⟨hSR.off.speIdle, fun _ =>
        (cycleEndRouting_iff z).2 ?_⟩
      refine ⟨hNS.1, hNS.2.1, hNS.2.2, hSR.user.noAArch32Above, hSR.user.aa64el0,
        ?_, hSR.off.mdscr.1⟩
      rw [hSR.user.el0]
      exact fun disabled => False.elim ((by decide : _ ≠ _) disabled)
    obtain ⟨w, endw, kept, level⟩ := SveV1.finishTaken ep hSR.btt
    have eq : EStateM.Result.ok () w = .ok () t := endw.symm.trans done
    cases eq
    exact ⟨level.trans body.1.1.user.el0, kept, BtypeNextCycle.userEnd_ok_btypeNext (t := t) done,
      (EntryA64.afterEarlyEnd body done).2⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
