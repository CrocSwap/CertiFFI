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
# `Release.Export.TwoRunAddSubImmG`: ADD/ADDS/SUB/SUBS (immediate) under `GcsInv` (D1634)

`TwoRunStepFullP` for the decoder on the four forms with invariant `GcsInv`, the invariant of the
branch rules in `TwoRunBranchGcs`, so ALU and branch steps chain in any order. The output policy
drops the written footprint (`Rd`, and NZCV for the flag-setting forms). Decoder level, not the
cycle. Premises: `hready` (`ReadyPub`, discharged by `readyPub`), `FeatureImpl` and PC public.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImmG
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Release.Export.FormsStepDataProcImm
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

-- The decoder-level two-run facts (`PairAt`, error case included).
export IsaWitness.Forms.TwoRun (add_decode_pairG adds_decode_pairG sub_decode_pairG
  subs_decode_pairG)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)
include hf hpc

theorem add_twoRunG (hready : ReadyPub pub (UserReady Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Add.form s ∧
        (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pubG false x hpc) hready
    (fun _ _ hu hu' hs => add_decode_pairG hf real x pc hs step_add_data hu hu')

theorem adds_twoRunG (hready : ReadyPub pub (UserReady Adds.form)) :
    TwoRunStepFullP (fun s t => UserReady Adds.form s ∧
        (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pubG true x hpc) hready
    (fun _ _ hu hu' hs => adds_decode_pairG hf real x pc hs step_adds_data hu hu')

theorem sub_twoRunG (hready : ReadyPub pub (UserReady Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Sub.form s ∧
        (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pubG false x hpc) hready
    (fun _ _ hu hu' hs => sub_decode_pairG hf real x pc hs step_sub_data hu hu')

theorem subs_twoRunG (hready : ReadyPub pub (UserReady Subs.form)) :
    TwoRunStepFullP (fun s t => UserReady Subs.form s ∧
        (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pubG true x hpc) hready
    (fun _ _ hu hu' hs => subs_decode_pairG hf real x pc hs step_subs_data hu hu')

end CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImmG
