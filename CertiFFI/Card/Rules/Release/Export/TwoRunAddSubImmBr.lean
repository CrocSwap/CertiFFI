/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.Export.TwoRunAddSubImmBr`: ADD/ADDS/SUB/SUBS (immediate) under `BrInv` (D1634)

`TwoRunStepFullP` for the decoder on the four forms with the branch invariant `BrInv`
(`Forms.TwoRun.BranchQuiet`), the same invariant as `TwoRunBranchBr`, so ALU and direct-branch
steps chain in either order. The output policy drops the written footprint (`Rd`, and NZCV for the
flag-setting forms). The level is the decoder (`__DecodeA64` on one encoding), not the cycle.
Premises: `hready` (`ReadyPub`), `FeatureImpl` and PC public.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImmBr
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Release.Export.FormsStepDataProcImm
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

-- The decoder-level two-run facts (`PairAt`, error case included).
export IsaWitness.Forms.TwoRun (add_decode_pairBr adds_decode_pairBr sub_decode_pairBr
  subs_decode_pairBr)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)
include hf hpc

theorem add_twoRunBr (hready : ReadyPub pub (UserReady Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Add.form s ∧
        (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((brLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => BrInv s.regs) :=
  twoRunStepFullP_of_pair (L := brLab pub pubMem) (Le := brLab pub pubMem)
    (L' := (brLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pubBr false x hpc) hready
    (fun _ _ hu hu' hs => add_decode_pairBr hf real x pc hs step_add_data hu hu')

theorem adds_twoRunBr (hready : ReadyPub pub (UserReady Adds.form)) :
    TwoRunStepFullP (fun s t => UserReady Adds.form s ∧
        (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((brLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => BrInv s.regs) :=
  twoRunStepFullP_of_pair (L := brLab pub pubMem) (Le := brLab pub pubMem)
    (L' := (brLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pubBr true x hpc) hready
    (fun _ _ hu hu' hs => adds_decode_pairBr hf real x pc hs step_adds_data hu hu')

theorem sub_twoRunBr (hready : ReadyPub pub (UserReady Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Sub.form s ∧
        (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((brLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => BrInv s.regs) :=
  twoRunStepFullP_of_pair (L := brLab pub pubMem) (Le := brLab pub pubMem)
    (L' := (brLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pubBr false x hpc) hready
    (fun _ _ hu hu' hs => sub_decode_pairBr hf real x pc hs step_sub_data hu hu')

theorem subs_twoRunBr (hready : ReadyPub pub (UserReady Subs.form)) :
    TwoRunStepFullP (fun s t => UserReady Subs.form s ∧
        (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((brLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => BrInv s.regs) :=
  twoRunStepFullP_of_pair (L := brLab pub pubMem) (Le := brLab pub pubMem)
    (L' := (brLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pubBr true x hpc) hready
    (fun _ _ hu hu' hs => subs_decode_pairBr hf real x pc hs step_subs_data hu hu')

end CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImmBr
