/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveBytePath
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Handler
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Step.Export.S3DataAbort

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

private theorem undefNotTaken {s z u : State} {el : BitVec 2} {rec : ExceptionRecord}
    {pc : BitVec 64} (phase : CycleExecReady s) (same : u.regs = s.regs)
    (run : AArch64_TakeException el rec pc 0 u = .error (.User (.Error_Undefined ())) z) :
    False := by
  have eq := (Decode.takeException_user_eq _ _ _ _ _ _ _
    (same ▸ phase.1.btt) (same ▸ phase.1.user.aarch64) run).1
  cases eq

theorem undefAccessFrame (p : Prog) {s z : State} (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (run : (checkSVE p).run s = .error (.User (.Error_Undefined ())) z) :
    GateFrame s z ∨ ∃ u, GateFrame s u ∧ p.run u = .error (.User (.Error_Undefined ())) z := by
  cases framedAccessPath p s (gb10_noSME matched) with
  | normal t same eq => exact .inr ⟨t, same, eq.symm.trans run⟩
  | undef t same eq => rw [run] at eq; cases eq; exact .inl same
  | vector t same el support eq =>
    obtain ⟨u, level, rec, hu, _, _, _, entry⟩ := vectorEntry t el support
    exact (undefNotTaken phase (hu.trans same.1) ((eq.trans entry).symm.trans run)).elim
  | fp t same el _ eq =>
    have user := phase.1.user
    obtain ⟨_, u, ⟨rec, level, _, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff el t
        (same.1 ▸ user.noAArch32Above) (same.1 ▸ user.aa64el0) (same.1 ▸ user.aarch64)
    rw [fpEntry] at eq
    exact (undefNotTaken phase (hu.1.trans same.1) ((eq.trans lead).symm.trans run)).elim

theorem undefByteFrame (k : Nat → Prog) (invalid bti : Bool) {s z : State}
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s =
      .error (.User (.Error_Undefined ())) z) :
    GateFrame s z ∨ (invalid = false ∧ ∃ u, GateFrame s u ∧
      (k (lengthAt s.regs).toNat).run u = .error (.User (.Error_Undefined ())) z) := by
  let v := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let p := k (lengthAt s.regs).toNat
  have frame : GateFrame s v := GateFrame.bumps _ _
  have chip : MatchesChipFull gb10 v.regs := frame.1.symm ▸ matched
  have run : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s =
      (gate bti (EodCases.eodW bti (if invalid then undefinedBody else checkSVE p))).run v := by
    cases hs : streaming s.regs <;>
      simp only [withVL, testRegs, IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test,
        hs, Bool.false_eq_true, ite_false, ite_true,
        IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_peek,
        IsaWitness.Std.BtiStep.bumpsState_regs, v, p]
  rw [run] at ran
  rcases gateCases (checkSVE p) invalid bti v chip with ⟨ok, eq⟩ | undef | ⟨_, bad⟩
  · have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      frame.1 phase
    rcases undefAccessFrame p live chip (eq.symm.trans ran) with same | ⟨u, same, step⟩
    · exact .inl (frame.trans same)
    · exact .inr ⟨ok, u, frame.trans same, step⟩
  · rw [ran] at undef
    rw [(EStateM.Result.error.inj undef).2]
    exact .inl frame
  · have user := phase.1.user
    obtain ⟨_, u, ⟨rec, _, _, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits v) v
        (frame.1 ▸ user.el0) (frame.1 ▸ user.noAArch32Above.2.2)
    exact (undefNotTaken phase (hu.1.trans frame.1) ((bad.trans lead).symm.trans ran)).elim

end CertiFFI.Card.Execution.Std.SveV1
