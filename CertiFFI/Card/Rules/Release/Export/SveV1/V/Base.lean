/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Base
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Fault.EntryEvents
import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.Release.Export.SveV1.P.AccessPath
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Access
public import IsaWitness.Chip.Export.SveV1.V.Entry
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Invalid
public import IsaWitness.Release.Export.DirectExitFacts
public import IsaWitness.ModelIface.Step.Interface.SveV1.BBase
public import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts

open IsaWitness.Std.SveV1 (spSavedLog)
open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
public section
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.ModelIface.Step.SveV1.V
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

open IsaWitness.Std.LdstKit IsaWitness.Std.SimdAccess Bytes
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

theorem spSaved (s : State) (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    ∃ z, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) z ∧
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨z, run, _, kept⟩ := spSavedLog s phase matched
  exact ⟨z, run, kept⟩

private theorem skipSame (ks : List Nat) (s : State) : Drive.Same s (skipState ks s) := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem spCase (p : Prog) (s v : State) (frame : Drive.Same s v)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State} (ran : (spCheckProg p).run v = .error (.User ex) t) :
    (t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
      t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) ∨
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      p.run u = .error (.User ex) t := by
  haveI := stepSupplier
  let ks := regime0Sites (bumpState 1352 v).regs ++ [667]
  let u := skipState ks (bumpState 1352 v)
  have preserved : Drive.Same v u := skipSame ks (bumpState 1352 v)
  have hr := preserved.1.trans frame.1
  simp only [spCheckProg, run_bump, run_skip, run_test] at ran
  split at ran
  · have ready := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr phase
    obtain ⟨z, eq, kept⟩ := spSaved u ready (hr ▸ matched)
    have err : (Call.exc .spAlignmentFault).run u =
        .error (.User (.Error_ExceptionTaken ())) z := eq
    rw [run_call, err] at ran
    cases ran
    rw [hr] at kept
    exact .inl kept
  · exact .inr ⟨u, hr, preserved.2.1.trans frame.2.1, preserved.2.2.2.trans frame.2.2.2, ran⟩

theorem baseSaved (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State}
    (ran : (selectBase rn active idle fetch).run s = .error (.User ex) t) :
    (t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
      t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) ∨
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (if active then fetch else idle).run u = .error (.User ex) t := by
  haveI := stepSupplier
  have refl : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
  cases active
  · simp only [selectBase, Bool.not_false, ite_true] at ran
    split at ran
    · let u := bumpState 514 s
      obtain ⟨check, took⟩ := IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts.undef_pure
        .bool trivial (nextLabel 514 s) u
      rw [run_choose, took] at ran
      cases check
      · exact .inr ⟨u, rfl, rfl, rfl, ran⟩
      · exact spCase idle s u ⟨rfl, rfl, rfl, rfl⟩ phase matched ran
    · exact .inr ⟨s, rfl, rfl, rfl, ran⟩
  · simp only [selectBase, Bool.not_true, Bool.false_eq_true, ite_false] at ran
    split at ran
    · exact spCase fetch s s refl phase matched ran
    · exact .inr ⟨s, rfl, rfl, rfl, ran⟩

end CertiFFI.Card.Rules.Std.SveV1
