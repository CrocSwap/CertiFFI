/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem exitSuffix {x : State} {decode : SailM Unit} (drawn : __InstrEnc × BitVec 32)
    (exit : RegisterExit (decode x))
    (sync : ∀ z, decode x = .error (.User (.Error_Undefined ())) z →
      CycleSynchronousEntryConfig z.regs)
    (taken : ∀ z, decode x = .error (.User (.Error_ExceptionTaken ())) z →
      BttNotReset z.regs ∧ z.regs.PSTATE.EL ≠ EL0) :
    ∃ t, BttNotReset t.regs ∧ RetireOrTaken decode drawn x t ∧
      (t.regs.PSTATE.EL = EL0 ↔ ∃ z, decode x = .ok () z) := by
  cases exit with
  | normal z ok phase =>
    obtain ⟨u, t, event, done, kept, level⟩ := finishRetired phase
    exact ⟨t, kept, .inl ⟨z, u, ok, event, done⟩,
      fun _ => ⟨z, ok⟩, fun _ => level⟩
  | undef z bad phase =>
    obtain ⟨t, handler, kept, levels, _⟩ :=
      finishUndefined phase (sync z bad) drawn.1 drawn.2
    refine ⟨t, kept, .inr ⟨_, z, bad, .inr ⟨rfl, handler⟩⟩, ?_, ?_⟩
    · intro user
      rw [user] at levels
      rcases levels with eq | eq <;> cases eq
    · rintro ⟨_, ok⟩
      rw [ok] at bad
      cases bad
  | taken z bad ready =>
    obtain ⟨hb, upper⟩ := taken z bad
    obtain ⟨t, done, kept, level⟩ := finishTaken (z := z)
      ((cycleEpilogueReady_iff z).2 ⟨ready.1, fun e => (cycleEndRouting_iff z).2 (ready.2 e)⟩) hb
    refine ⟨t, kept, .inr ⟨_, z, bad, .inl ⟨rfl, done⟩⟩, ?_, ?_⟩
    · exact fun user => (upper (level.symm.trans user)).elim
    · rintro ⟨_, ok⟩
      rw [ok] at bad
      cases bad

end CertiFFI.Card.Execution.Std.SveV1
