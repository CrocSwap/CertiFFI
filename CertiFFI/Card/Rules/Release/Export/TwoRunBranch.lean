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
# `Release.Export.TwoRunBranch`: two-run rules for direct branches and RET (D1634)

The Grades single-step contract (`TwoRunStepP`) for the model's decoder on B, BL, B.cond, CBZ,
CBNZ, TBZ, TBNZ and RET, for arbitrary operands, from `Forms.TwoRun.publicForm_decode_pair`.
The level is the decoder (`__DecodeA64` on one encoding), not the whole fetch-decode cycle.

Named premises, all hypotheses (none is an axiom):
* `hR`: every location the form reads is public (the flags for B.cond, the tested register for
  CBZ/TBZ, X30 for RET, and the feature and branch-control registers);
* `hcall`: two-run facts for the form's model calls (`CallsPair`: profiling and the
  branch-target hook; GCS push/pop for BL/RET);
* `hundef`: two-run fact for value draws (`UndefPair`);
* `hvl`: no `vlow` location is public (writes then never partially overwrite a public location).
The label is kept: the output policy is the input policy.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunBranch
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- The rule for any form whose read set is public, at the Grades contract. -/
theorem publicForm_twoRun (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (pub : List Loc) (pubMem : Nat → Prop)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue d.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low ⟨pub, pubMem, fun _ => True⟩ s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  twoRunStepP_of_pair (L := ⟨pub, pubMem, fun _ => True⟩) (Le := ⟨pub, pubMem, fun _ => True⟩)
    (L' := ⟨pub, pubMem, fun _ => True⟩) (fun _ h => h) hpc
    (fun _ _ hu hu' hs => publicForm_decode_pair f d hd hl hstep hR
      (closed_of_noVlow hvl hw) (fun _ _ _ _ _ _ => trivial) hcall hundef
      hctx real x pc hu hu' hs)

/-- `publicForm_twoRun` with progress equivalence (`TwoRunStepFullP`), given that `UserReady` is
decided by the public registers (`ReadyPub`, a named premise). -/
theorem publicForm_twoRunFull (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (pub : List Loc) (pubMem : Nat → Prop)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue d.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low ⟨pub, pubMem, fun _ => True⟩ s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (hready : ReadyPub pub (UserReady f))
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  twoRunStepFullP_of_pair (L := ⟨pub, pubMem, fun _ => True⟩)
    (Le := ⟨pub, pubMem, fun _ => True⟩) (L' := ⟨pub, pubMem, fun _ => True⟩) (fun _ h => h) hpc
    hready
    (fun _ _ hu hu' hs => publicForm_decode_pair f d hd hl hstep hR
      (closed_of_noVlow hvl hw) (fun _ _ _ _ _ _ => trivial) hcall hundef
      hctx real x pc hu hu' hs)

-- The decoder-level two-run fact (`PairAt`, error case included) for any public-read form.
export IsaWitness.Forms.TwoRun (publicForm_decode_pair)

/-- B: `publicForm_twoRun` at `Forms.Branch.B`. -/
theorem b_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.B.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.B.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_b_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- BL: `publicForm_twoRun` at `Forms.Branch.BL`. -/
theorem bl_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BL.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.BL.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- BCond: `publicForm_twoRun` at `Forms.Branch.BCond`. -/
theorem bcond_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BCond.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.BCond.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_bcond_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- CBZ: `publicForm_twoRun` at `Forms.Branch.CBZ`. -/
theorem cbz_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.CBZ.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_cbz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- CBNZ: `publicForm_twoRun` at `Forms.Branch.CBNZ`. -/
theorem cbnz_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBNZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.CBNZ.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_cbnz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- TBZ: `publicForm_twoRun` at `Forms.Branch.TBZ`. -/
theorem tbz_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.TBZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.TBZ.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_tbz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- TBNZ: `publicForm_twoRun` at `Forms.Branch.TBNZ`. -/
theorem tbnz_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.TBNZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.TBNZ.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl step_tbnz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- RET: `publicForm_twoRun` at `Forms.Branch.RET`. -/
theorem ret_twoRun (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.RET.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.RET.data.Fields) (pc : Int) :
    TwoRunStepP (fun s t => UserReady Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
          .ok () t)
      (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub pubMem) (fun _ => True) :=
  publicForm_twoRun _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) real x pc

/-- B: `publicForm_twoRunFull` at `Forms.Branch.B`. -/
theorem b_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.B.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form))
    (real : Type) [SailReal real] (x : Forms.Branch.B.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_b_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BL: `publicForm_twoRunFull` at `Forms.Branch.BL`. -/
theorem bl_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BL.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.BL.form))
    (real : Type) [SailReal real] (x : Forms.Branch.BL.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BCond: `publicForm_twoRunFull` at `Forms.Branch.BCond`. -/
theorem bcond_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BCond.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form))
    (real : Type) [SailReal real] (x : Forms.Branch.BCond.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_bcond_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBZ: `publicForm_twoRunFull` at `Forms.Branch.CBZ`. -/
theorem cbz_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form))
    (real : Type) [SailReal real] (x : Forms.Branch.CBZ.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_cbz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBNZ: `publicForm_twoRunFull` at `Forms.Branch.CBNZ`. -/
theorem cbnz_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBNZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form))
    (real : Type) [SailReal real] (x : Forms.Branch.CBNZ.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_cbnz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBZ: `publicForm_twoRunFull` at `Forms.Branch.TBZ`. -/
theorem tbz_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.TBZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBZ.form))
    (real : Type) [SailReal real] (x : Forms.Branch.TBZ.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_tbz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBNZ: `publicForm_twoRunFull` at `Forms.Branch.TBNZ`. -/
theorem tbnz_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.TBNZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBNZ.form))
    (real : Type) [SailReal real] (x : Forms.Branch.TBNZ.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl step_tbnz_data (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- RET: `publicForm_twoRunFull` at `Forms.Branch.RET`. -/
theorem ret_twoRunFull (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.RET.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.RET.form))
    (real : Type) [SailReal real] (x : Forms.Branch.RET.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun _ => True) :=
  publicForm_twoRunFull _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form (by decide) pub pubMem hpc hvl hR hcall hundef
    (btiCases_ctx _ _ _ hf) hready real x pc

end CertiFFI.Card.Rules.Release.Export.TwoRunBranch
