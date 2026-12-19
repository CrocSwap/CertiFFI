/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect

/-!
# `Release.Export.TwoRunBranchBr`: direct branches with no call or draw premise (D1634)

`TwoRunStepFullP` for the model's decoder on B, B.cond, CBZ, CBNZ, TBZ and TBNZ under the branch
invariant `BrInv` (PSTATE.BTYPE clear; SPE and BRBE not implemented). Under it no model call and no
value draw is reachable (`Forms.TwoRun.Quiet`), so, unlike `TwoRunBranch`, these rules take no
`CallsPair` and no `UndefPair`. `BrInv` implies `NoBti` (`brInv_noBti`), the invariant of the ALU
rules. The level is the decoder (`__DecodeA64` on one encoding), not the fetch-decode cycle.

Premises (hypotheses): `hR` (every location the form reads is public: the flags for B.cond, the
tested register for CB*/TB*, PC, the feature and branch-control registers), `hready`
(`ReadyPub`: UserReady is decided by the public registers), `FeatureImpl` and PC public, and no
public `vlow` location (`hvl`; public SIMD low halves are out of scope).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunBranchBr
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

/-- Any public-read form whose programs are quiet under `BrInv`, at the full Grades contract. -/
theorem quietForm_twoRunFull (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) (hw : ∀ w ∈ d.writes, isVlow w = false)
    (hwb : ∀ w ∈ d.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false)
    (pub : List Loc) (pubMem : Nat → Prop)
    (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ d.reads, l ∈ pub)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      Quiet BrInv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low (brLab pub pubMem) s s' →
      c.ctx.Holds s.regs → c.ctx.Holds s'.regs)
    (hready : ReadyPub pub (UserReady f))
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  twoRunStepFullP_of_pair (L := brLab pub pubMem) (Le := brLab pub pubMem)
    (L' := brLab pub pubMem) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => quietForm_decode_pair f d hd hl hstep hR (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => brInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) h)
      hq hctx real x pc hu hu' hs)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hvl : ∀ l ∈ pub, isVlow l = false)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hvl

/-- B: `quietForm_twoRunFull` at `Forms.Branch.B`. -/
theorem b_twoRunBr (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form))
    (x : Forms.Branch.B.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_b_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (quiet_B (fun _ h => h)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- BCond: `quietForm_twoRunFull` at `Forms.Branch.BCond`. -/
theorem bcond_twoRunBr (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form))
    (x : Forms.Branch.BCond.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_bcond_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (quiet_BCond (fun _ h => h)))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBZ: `quietForm_twoRunFull` at `Forms.Branch.CBZ`. -/
theorem cbz_twoRunBr (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form))
    (x : Forms.Branch.CBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_cbz_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (fun _ => quiet_Compare (fun _ h => h) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- CBNZ: `quietForm_twoRunFull` at `Forms.Branch.CBNZ`. -/
theorem cbnz_twoRunBr (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form))
    (x : Forms.Branch.CBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_cbnz_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (fun _ => quiet_Compare (fun _ h => h) _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBZ: `quietForm_twoRunFull` at `Forms.Branch.TBZ`. -/
theorem tbz_twoRunBr (hR : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBZ.form))
    (x : Forms.Branch.TBZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_tbz_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (fun _ => quiet_BitTest (fun _ h => h) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

/-- TBNZ: `quietForm_twoRunFull` at `Forms.Branch.TBNZ`. -/
theorem tbnz_twoRunBr (hR : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hready : ReadyPub pub (UserReady Forms.Branch.TBNZ.form))
    (x : Forms.Branch.TBNZ.data.Fields) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.TBNZ.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => BrInv s.regs) :=
  quietForm_twoRunFull _ _ rfl rfl
    step_tbnz_data (by decide) (by decide) pub pubMem hpc hvl hR
    (quiet_btiCases (fun _ h => h) _ _ _ (fun _ => quiet_BitTest (fun _ h => h) _ _ _ _ _))
    (btiCases_ctx _ _ _ hf) hready real x pc

end CertiFFI.Card.Rules.Release.Export.TwoRunBranchBr
