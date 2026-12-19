/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.Export.TwoRunStepWitness`: the step relations are inhabited (D1634)

Non-vacuity of the step relations of the `GcsInv` rules (`TwoRunBranchGcs`, `TwoRunAddSubImmG`)
and of `TwoRunWitness.b_twoRunBr_witness`: for each of B, B.cond, CBZ, CBNZ, TBZ, TBNZ, BL, RET,
ADD, ADDS, SUB, SUBS, every encoding and every PC there is a state that is `UserReady` for the form
and satisfies `GcsInv` (hence `BrInv`), from which `__DecodeA64` returns `.ok`.
The state is `wState`: EL0 AArch64, the inventory's ready configuration with SPE, BRBE and GCS not
implemented (the configuration premise the invariant names).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunStepWitness
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect IsaWitness.Release.Export.FormsStep.BranchGcs
open IsaWitness.Release.Export.FormsStepDataProcImm IsaWitness.Forms.Impl.Forms.AddSubImm
set_option autoImplicit false

export IsaWitness.Forms.TwoRun (wState wState_ready wState_gcsInv quietOkForm_ok)

/-- The B step relation, under `GcsInv`, is inhabited at every encoding and PC. -/
theorem b_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.B.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.B.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_b_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_B (fun _ h => h))) real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem bcond_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.BCond.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.BCond.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_bcond_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_BCond (fun _ h => h)))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem cbz_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.CBZ.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.CBZ.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_cbz_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (fun _ => quietOk_Compare (fun _ h => h) _ _ _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem cbnz_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.CBNZ.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.CBNZ.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_cbnz_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (fun _ => quietOk_Compare (fun _ h => h) _ _ _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem tbz_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.TBZ.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.TBZ.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_tbz_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (fun _ => quietOk_BitTest (fun _ h => h) _ _ _ _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem tbnz_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.TBNZ.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.TBNZ.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_tbnz_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (fun _ => quietOk_BitTest (fun _ h => h) _ _ _ _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem bl_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.BL.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.BL.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_BL (fun _ h => h)))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem ret_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.RET.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.RET.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_RET (fun _ h => h)))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem add_step_inhabited (real : Type) [SailReal real] (x : Add.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Add.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Add.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_add_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_addSubImm _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem adds_step_inhabited (real : Type) [SailReal real] (x : Adds.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Adds.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Adds.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_adds_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_addSubImm _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem sub_step_inhabited (real : Type) [SailReal real] (x : Sub.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Sub.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Sub.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_sub_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_addSubImm _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

theorem subs_step_inhabited (real : Type) [SailReal real] (x : Subs.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Subs.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Subs.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_subs_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_addSubImm _ _))
    real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

end CertiFFI.Card.Rules.Release.Export.TwoRunStepWitness
