/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.DirectExit
public import CertiFFI.Card.Execution.Release.Export.FpRoute
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import CertiFFI.Card.Execution.Release.Export.IntegralExit
public import CertiFFI.Card.Execution.Release.Export.SimdIntegralExit
public import CertiFFI.Card.Execution.Release.Export.CheckedFpCompare
public import CertiFFI.Card.Execution.Release.Export.CheckedFpWidth
public import CertiFFI.Card.Execution.Release.Export.SimdScaledExit
public import CertiFFI.Card.Execution.Release.Export.CheckedFpImm
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (AccessExit CheckedAccess TrapProjection)
open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Release
open IsaWitness.Release.Export.UserAccess
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.S3CallSub CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining

theorem guardEntry {s mid : State} (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) (same : Drive.Same s mid)
    {el : BitVec 2} {rec : ExceptionRecord}
    (target : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3)
    (kind : EntryLivenessKind rec.exceptype) (pa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec s.regs._PC 0 mid =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  have phase : CycleExecReady mid :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_same_ready
      same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  obtain ⟨t, run, ep, eq⟩ := entryAt mid el rec phase (same.1 ▸ frame) (by
    rw [same.1]
    rcases target with rfl | ⟨rfl, en⟩ | rfl
    · exact ⟨.inl rfl, rfl, fun h => absurd h (by decide), .inl kind, pa⟩
    · exact ⟨.inr (.inl rfl), availableEL2 en, fun _ => en, .inl kind, pa⟩
    · exact ⟨.inr (.inr rfl), ready.2.2.1, fun h => absurd h (by decide), .inl kind, pa⟩)
  rw [same.1] at run
  exact ⟨t, run, ep, eq.trans (projRegs_congr same.1)⟩


theorem trapProjection : TrapProjection := by
  refine ⟨directEntry, ?_, ?_⟩
  · intro s target ready frame premise
    have usr := ready.1.user
    obtain ⟨next, mid, ⟨rec, el, route, pa, step⟩, same, run⟩ :=
      fpTrap_handoff target s usr.noAArch32Above usr.aa64el0 usr.aarch64
    have lvl : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3 := by
      rcases route with ⟨rfl, en, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl ⟨rfl, en⟩)
      rcases premise with (one | two) | (⟨three, _⟩ | bad)
      · exact .inl one
      · exact .inr (.inl two)
      · exact .inr (.inr three)
      · cases bad
    have kind : EntryLivenessKind rec.exceptype := by
      rcases route with ⟨_, _, k⟩ | ⟨_, k⟩ <;>
        rw [k, IsaWitness.Std.Exception.entryLivenessKind_iff] <;> simp
    obtain ⟨t, taken, ep, eq⟩ := guardEntry ready frame same lvl kind pa
    exact ⟨t, run.trans (by rw [step]; exact taken), ep, eq⟩
  · intro s ready frame
    have usr := ready.1.user
    obtain ⟨next, mid, ⟨rec, k, _, pa, step⟩, same, run⟩ :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits s) s
        usr.el0
        usr.noAArch32Above.2.2
    let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    have lvl : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3 := by
      unfold el
      rw [el2Enabled_eq_el2At' s usr.noAArch32Above usr.aa64el0]
      unfold undefTarget
      cases he : SimdAccess.el2At s.regs <;>
        cases ht : (Register.HCR_EL2.get s.regs).getLsbD 27 <;> simp [EL1, EL2]
    obtain ⟨t, taken, ep, eq⟩ := guardEntry ready frame same lvl
      (by rw [k, IsaWitness.Std.Exception.entryLivenessKind_iff]; simp) pa
    exact ⟨t, run.trans (by rw [step]; exact taken), ep, eq⟩


theorem checkAdvSimd_actual {W : Footprint} {x : State} {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p) :=
  IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd trapProjection h


theorem checkedFpImm_actual : CheckedAccess formsFpImm := checkedFpImm trapProjection


theorem checkedFpIntegral_actual : CheckedAccess formsFpIntegral := by
  letI := fpEntry
  exact checkedFpIntegral trapProjection

theorem checkedFpSimdIntegral_actual : CheckedAccess formsFpSimdIntegral := by
  letI := fpEntry
  exact checkedFpSimdIntegral trapProjection

theorem checkedFpCompareSign_actual : CheckedAccess formsFpCompareSign := by
  letI := fpEntry
  exact checkedFpCompareSign trapProjection

theorem checkedFpWidth_actual : CheckedAccess formsFpWidth := by
  letI := fpEntry
  exact checkedFpWidth trapProjection

theorem checkedSimdScaled_actual : CheckedAccess formsSimdScaled := by
  letI := fpEntry
  exact checkedSimdScaled trapProjection

end CertiFFI.Card.Execution.Release.Export.Access
