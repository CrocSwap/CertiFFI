/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs

/-!
# `Release.Export.TwoRunBranchProfile`: the eight branch forms with SPE/BRBE possibly implemented

`TwoRunStepFullP` for the decoder on B, B.cond, CBZ, CBNZ, TBZ, TBNZ, BL and RET under `ProfInv`
(BTYPE clear and FEAT_GCS not implemented; SPE and BRBE may be implemented), with ONE named OPEN
premise `hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩` (the profiling calls
`SPEBranch`/`BRBEBranch` are two-run related). The not-taken SPE address draw needs no premise.
Discharge path and estimate for `ProfilePair`: see `Forms.TwoRun.BranchProfile`. For
configurations without SPE and BRBE, `TwoRunBranchGcs` gives the same rules with no premise.
The level is the decoder (`__DecodeA64` on one encoding), not the cycle (D1634).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunBranchProfile
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- Any public-read form whose programs are `QuietP` under `ProfInv`, at the full Grades contract,
given `ProfilePair` (OPEN). -/
theorem quietPForm_twoRunFull (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (hwb : ∀ w ∈ d.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false)
    (pub : List Loc) (pubMem : Nat → Prop)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      QuietP ProfInv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low ⟨pub, pubMem, ProfInv⟩ s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (hready : ReadyPub pub (UserReady f))
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  twoRunStepFullP_of_pair (L := ⟨pub, pubMem, ProfInv⟩) (Le := ⟨pub, pubMem, ProfInv⟩)
    (L' := ⟨pub, pubMem, ProfInv⟩) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => quietPForm_decode_pair f d hd hl hstep hR (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => profInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) h)
      hprof hq hctx real x pc hu hu' hs)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
  (hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hvl hprof

/-- B under `ProfInv`. -/
theorem b_twoRunP (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form))
    (x : Forms.Branch.B.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_b_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_B (I := ProfInv)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BCond under `ProfInv`. -/
theorem bcond_twoRunP (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form))
    (x : Forms.Branch.BCond.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_bcond_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_BCond (I := ProfInv)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBZ under `ProfInv`. -/
theorem cbz_twoRunP (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form))
    (x : Forms.Branch.CBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_cbz_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_Compare (I := ProfInv) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBNZ under `ProfInv`. -/
theorem cbnz_twoRunP (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form))
    (x : Forms.Branch.CBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_cbnz_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_Compare (I := ProfInv) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBZ under `ProfInv`. -/
theorem tbz_twoRunP (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBZ.form))
    (x : Forms.Branch.TBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_tbz_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_BitTest (I := ProfInv) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBNZ under `ProfInv`. -/
theorem tbnz_twoRunP (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBNZ.form))
    (x : Forms.Branch.TBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl step_tbnz_data (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_BitTest (I := ProfInv) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BL under `ProfInv`. -/
theorem bl_twoRunP (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.BL.form))
    (x : Forms.Branch.BL.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_BL (fun _ h => h)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- RET under `ProfInv`. -/
theorem ret_twoRunP (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.RET.form))
    (x : Forms.Branch.RET.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => ProfInv s.regs) :=
  quietPForm_twoRunFull _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form (by decide) (by decide)
    pub pubMem hpc hvl hR hprof
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_RET (fun _ h => h)))
    (btiCases_ctx _ _ _ hf) hready real x pc

end CertiFFI.Card.Rules.Release.Export.TwoRunBranchProfile
