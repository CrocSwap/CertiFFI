/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Base
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Entry
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.LdstKit Bytes
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

theorem spFaultEvents (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ z, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) z ∧
      z.events = s.events := by
  obtain ⟨z, run, log, _⟩ := spSavedLog s phase matched
  exact ⟨z, run, log⟩

theorem baseEvents (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State} (ran : (selectBase rn active idle fetch).run s =
      .error (.User ex) t) :
    t.events = s.events ∨
      ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
        (if active then fetch else idle).run u = .error (.User ex) t := by
  obtain ⟨u, frame, step⟩ := selectEntry rn active idle fetch s
  have regs : u.regs = s.regs := congrArg (·.regs) frame
  have log : u.events = s.events := congrArg (·.events) frame
  rcases step with next | ⟨_, _, bad⟩
  · exact .inr ⟨u, regs, congrArg (·.mem) frame, log, next.symm.trans ran⟩
  · have ready := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs phase
    obtain ⟨z, fault, kept⟩ := spFaultEvents u ready (regs ▸ matched)
    rw [bad, fault] at ran
    cases ran
    exact .inl (kept.trans log)

end CertiFFI.Card.Execution.Std.SveV1
