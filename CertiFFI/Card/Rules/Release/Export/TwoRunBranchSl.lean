/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs

/-!
# [X] `Release.Export.TwoRunBranchSl`: `SLab` lifts of 7 branch & call forms (D1760 B1-WS1)

Lifts the 7 already-proved public-condition / public-target branch & call rules (`B`, `BL`,
`B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`) from `Lab` (`TwoRunBranchProfile`) to `SLab`
(`TwoRunStepFullP` carrying an arbitrary ClaimCard state invariant `cardInv` implying
`ProfInv ∧ sinv`), matching `TwoRunAluShift.ret_twoRunFull_sl`.

Together with `TwoRunAluShift.ret_twoRunFull_sl`, all 8 direct/conditional/call/return branch
forms carry `SLab` state invariants for C6 cycle composition.

OPEN premise: `ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩` (same as `TwoRunBranchProfile`).
Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunBranchSl
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- Generic `SLab` lift of any `QuietP` public-read branch form to `TwoRunStepFullP` carrying an
arbitrary ClaimCard state invariant `cardInv` implying `ProfInv ∧ sinv`. -/
theorem quietPForm_twoRunFull_sl (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (hwb : ∀ w ∈ d.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩)
    (hcard : ∀ s, cardInv s → ProfInv s.regs ∧ sinv s)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      QuietP (I := ProfInv) (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State,
      Low { pub := pub, pubMem := pubMem, inv := ProfInv } s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
    (hok : ∀ s t, UserReady f s → sinv s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → sinv t)
    (herr : ∀ s e t, UserReady f s → sinv s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady f s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady f)) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv
    (S := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    (Se := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    (S' := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun {s s'} hu hu' hs =>
      SPairAt.ofPairAt
        (quietPForm_decode_pair f d hd hl hstep hR (closed_of_noVlow hvl hw)
          (fun _ _ fr hsub _ h => profInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
            (fun w hm => (hwb w (hsub w hm)).2) h)
          hprof hq hctx real x pc hu hu' hs.1)
        (fun _ t h => hok s t hu hs.2.1 h)
        (fun _ t' h => hok s' t' hu' hs.2.2 h)
        (fun e t h => herr s e t hu hs.2.1 h)
        (fun e' t' h => herr s' e' t' hu' hs.2.2 h))

variable {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hvl : ∀ l ∈ pub, isVlow l = false)
  (hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩)
  (hcard : ∀ s, cardInv s → ProfInv s.regs ∧ sinv s)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hvl hprof hcard

/-- `B` lifted to `SLab`. -/
theorem b_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (x : Forms.Branch.B.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.B.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.B.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.B.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_b_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_B (I := ProfInv)))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `BL` lifted to `SLab`. -/
theorem bl_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (x : Forms.Branch.BL.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.BL.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.BL.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.BL.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.BL.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_BL (fun _ h => h)))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `B.cond` lifted to `SLab` (public `NZCV` condition). -/
theorem bcond_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (x : Forms.Branch.BCond.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.BCond.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.BCond.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.BCond.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_bcond_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (quietP_BCond (I := ProfInv)))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `CBZ` lifted to `SLab` (public `Rt` condition). -/
theorem cbz_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (x : Forms.Branch.CBZ.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.CBZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.CBZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.CBZ.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_cbz_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_Compare (I := ProfInv) _ _ _ _))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `CBNZ` lifted to `SLab` (public `Rt` condition). -/
theorem cbnz_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (x : Forms.Branch.CBNZ.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.CBNZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.CBNZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.CBNZ.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_cbnz_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_Compare (I := ProfInv) _ _ _ _))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `TBZ` lifted to `SLab` (public `Rt` condition). -/
theorem tbz_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (x : Forms.Branch.TBZ.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.TBZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.TBZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.TBZ.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBZ.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_tbz_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_BitTest (I := ProfInv) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

/-- `TBNZ` lifted to `SLab` (public `Rt` condition). -/
theorem tbnz_twoRunFull_sl (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (x : Forms.Branch.TBNZ.data.Fields)
    (hok : ∀ s t, UserReady Forms.Branch.TBNZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.TBNZ.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Forms.Branch.TBNZ.form s →
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBNZ.form)) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  quietPForm_twoRunFull_sl _ _ rfl rfl step_tbnz_data (by decide) (by decide)
    hpc hvl hR hprof hcard
    (quietP_btiCases (fun _ h => h) _ _ _ (fun _ => quietP_BitTest (I := ProfInv) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) real x pc hok herr hcard_step hready

end CertiFFI.Card.Rules.Release.Export.TwoRunBranchSl
