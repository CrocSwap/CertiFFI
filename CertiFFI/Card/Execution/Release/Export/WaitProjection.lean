/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysErrorCalls
import CertiFFI.Card.Execution.Release.Export.GuardActual
import IsaWitness.ModelIface.Step.Export.UserWaitEntry
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
public section
open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private theorem waitEntry {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    WaitEntryDone [] u (TakenRegs r) := by
  intro v mid t el rec hv kind _ _ _ ht _ en _ _ same pa take
  have target : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At v.regs = true) ∨ el = EL3 :=
    ht.imp_right fun h => .inl ⟨h, en h⟩
  obtain ⟨t', run, ep, eq⟩ := guardEntry hv.1.1.1 hv.1.1.2.1 same target
    (rec := rec) (by
      rw [kind, IsaWitness.Std.Exception.entryLivenessKind_iff]; simp) pa
  rw [take] at run
  cases run
  exact fun _ => ⟨ep, eq.trans ((projRegs_congr hv.2).trans (projRegs_of_execInvP hi))⟩

private theorem waitEl3 {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    WfxEl3Callback [] u (fun v => projRegs v = projRegs r) (TakenRegs r) := by
  intro v rec hv kind _ _ pa
  have same : Drive.Same v v := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨t, run, ep, eq⟩ := guardEntry hv.1.1.1 hv.1.1.2.1 same (el := 3#2) (.inr (.inr rfl))
    (rec := rec) (by
      rw [kind, IsaWitness.Std.Exception.entryLivenessKind_iff]; simp) pa
  rw [run]
  have taken : TakenRegs r t :=
    fun _ => ⟨ep, eq.trans ((projRegs_congr hv.2).trans (projRegs_of_execInvP hi))⟩
  exact ⟨by decide, by simpa [IsExceptionTaken] using taken⟩

theorem wait_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (h : SystemHintOp) (hw : h = .SystemHintOp_WFE ∨ h = .SystemHintOp_WFI) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint h)).run u) := by
  apply projectedTerminal (m := (Call.userSys (.hint h)).run) hi
  intro hu
  have preserve : EdscrPreserved12 := fun el rec ret off s t hel ctx quiet brbe take =>
    IsaWitness.ModelIface.Arch.S3El3Traps.Facts.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) ctx quiet brbe take
  have steps := IsaWitness.ModelIface.Step.Export.UserWaitEntry.waitSteps preserve
    (by simp : ([] : Footprint).Pairwise Exception.Disj) hu
    (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne) (waitEntry hi) (waitEl3 hi)
  rcases hw with rfl | rfl
  · exact steps.1
  · exact steps.2

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
