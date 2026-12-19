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
# `Release.Export.TwoRunBranchGcs`: all eight branch forms under one invariant (D1634)

`TwoRunStepFullP` for the decoder on B, B.cond, CBZ, CBNZ, TBZ, TBNZ, BL and RET under `GcsInv`
(`BrInv`, i.e. BTYPE clear and SPE/BRBE not implemented, and FEAT_GCS not implemented: a named
configuration premise carried in the invariant, chip-agnostic). Under it no model call and no
value draw is reachable, so there is no `CallsPair` or `UndefPair` premise; the GCS push of BL and
pop of RET are unreachable. BL writes the public return address to X30; RET reads its target from
a public register. The level is the decoder (`__DecodeA64` on one encoding), not the cycle.
Premises: `hR` (reads public), `hready` (`ReadyPub`, discharged by `readyPub`), `FeatureImpl` and
PC public, no public `vlow` location.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunBranchGcs
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- Any public-read form whose programs are quiet under `GcsInv`, at the full Grades contract. -/
theorem quietForm_twoRunFullG (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (hwb : ∀ w ∈ d.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false)
    (pub : List Loc) (pubMem : Nat → Prop)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      Quiet GcsInv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low ⟨pub, pubMem, GcsInv⟩ s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (hready : ReadyPub pub (UserReady f))
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := ⟨pub, pubMem, GcsInv⟩) (Le := ⟨pub, pubMem, GcsInv⟩)
    (L' := ⟨pub, pubMem, GcsInv⟩) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => quietForm_decode_pair f d hd hl hstep hR (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => gcsInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) h)
      hq hctx real x pc hu hu' hs)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hvl

/-- B under `GcsInv`. -/
theorem b_twoRunG (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form))
    (x : Forms.Branch.B.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_b_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (quiet_B (fun _ h => h.1)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BCond under `GcsInv`. -/
theorem bcond_twoRunG (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form))
    (x : Forms.Branch.BCond.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_bcond_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (quiet_BCond (fun _ h => h.1)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBZ under `GcsInv`. -/
theorem cbz_twoRunG (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form))
    (x : Forms.Branch.CBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_cbz_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (fun _ => quiet_Compare (fun _ h => h.1) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBNZ under `GcsInv`. -/
theorem cbnz_twoRunG (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form))
    (x : Forms.Branch.CBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_cbnz_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (fun _ => quiet_Compare (fun _ h => h.1) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBZ under `GcsInv`. -/
theorem tbz_twoRunG (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBZ.form))
    (x : Forms.Branch.TBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_tbz_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (fun _ => quiet_BitTest (fun _ h => h.1) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBNZ under `GcsInv`. -/
theorem tbnz_twoRunG (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBNZ.form))
    (x : Forms.Branch.TBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl step_tbnz_data (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (fun _ => quiet_BitTest (fun _ h => h.1) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BL under `GcsInv`. -/
theorem bl_twoRunG (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.BL.form))
    (x : Forms.Branch.BL.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (quiet_BL))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- RET under `GcsInv`. -/
theorem ret_twoRunG (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.RET.form))
    (x : Forms.Branch.RET.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  quietForm_twoRunFullG _ _ rfl rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form (by decide) (by decide)
    pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h.1) _ _ _ (quiet_RET))
    (btiCases_ctx _ _ _ hf) hready real x pc

end CertiFFI.Card.Rules.Release.Export.TwoRunBranchGcs
