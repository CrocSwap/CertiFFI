/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImmDefs
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# [X] `Release.Export.TwoRunAddSubImm`: CT0 two-run rules, ADD/ADDS/SUB/SUBS (immediate) (D1634)

The Grades single-step contract (`TwoRunStepP`) for the model's decoder on each form, for every
field value (operands, destination, immediate, shift), every instruction address and every real
carrier, from any public register set `pub` that contains the feature field and the PC, and any
public byte set. The output policy makes the written footprint secret (`Lab.drop`); the
observation (`gradeCycleObs`) is equal whatever the secret registers and bytes hold. Scope: the
normal retirement; the invariant is "no pending branch-target fault" (`NoBti`).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImm
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Release.Export.FormsStepDataProcImm
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair twoRunStepP_of_pair)
set_option autoImplicit false

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)

include hf hpc

theorem add_twoRun :
    TwoRunStepP (fun s t => UserReady Add.form s ∧
        (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x false) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc)
    (fun _ _ hu hu' hs => add_decode_pair hf real x pc hs step_add_data hu hu')

theorem adds_twoRun :
    TwoRunStepP (fun s t => UserReady Adds.form s ∧
        (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x true) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc)
    (fun _ _ hu hu' hs => adds_decode_pair hf real x pc hs step_adds_data hu hu')

theorem sub_twoRun :
    TwoRunStepP (fun s t => UserReady Sub.form s ∧
        (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x false) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc)
    (fun _ _ hu hu' hs => sub_decode_pair hf real x pc hs step_sub_data hu hu')

theorem subs_twoRun :
    TwoRunStepP (fun s t => UserReady Subs.form s ∧
        (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x true) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc)
    (fun _ _ hu hu' hs => subs_decode_pair hf real x pc hs step_subs_data hu hu')

/-- `add_twoRun` with progress equivalence (`TwoRunStepFullP`), given that `UserReady` is decided
by the public registers (`ReadyPub`, a named premise). -/
theorem add_twoRunFull (hready : ReadyPub pub (UserReady Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Add.form s ∧
        (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => NoBti s.regs) :=
  twoRunStepFullP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc) hready
    (fun _ _ hu hu' hs => add_decode_pair hf real x pc hs step_add_data hu hu')

/-- `adds_twoRun` with progress equivalence (`TwoRunStepFullP`), given that `UserReady` is decided
by the public registers (`ReadyPub`, a named premise). -/
theorem adds_twoRunFull (hready : ReadyPub pub (UserReady Adds.form)) :
    TwoRunStepFullP (fun s t => UserReady Adds.form s ∧
        (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => NoBti s.regs) :=
  twoRunStepFullP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc) hready
    (fun _ _ hu hu' hs => adds_decode_pair hf real x pc hs step_adds_data hu hu')

/-- `sub_twoRun` with progress equivalence (`TwoRunStepFullP`), given that `UserReady` is decided
by the public registers (`ReadyPub`, a named premise). -/
theorem sub_twoRunFull (hready : ReadyPub pub (UserReady Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Sub.form s ∧
        (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (resultFootprint false x)).pub pubMem
      (fun s => NoBti s.regs) :=
  twoRunStepFullP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc) hready
    (fun _ _ hu hu' hs => sub_decode_pair hf real x pc hs step_sub_data hu hu')

/-- `subs_twoRun` with progress equivalence (`TwoRunStepFullP`), given that `UserReady` is decided
by the public registers (`ReadyPub`, a named premise). -/
theorem subs_twoRunFull (hready : ReadyPub pub (UserReady Subs.form)) :
    TwoRunStepFullP (fun s t => UserReady Subs.form s ∧
        (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (resultFootprint true x)).pub pubMem
      (fun s => NoBti s.regs) :=
  twoRunStepFullP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc) hready
    (fun _ _ hu hu' hs => subs_decode_pair hf real x pc hs step_subs_data hu hu')

-- The decoder-level two-run facts (`PairAt`, error case included), finer than `TwoRunStepP`.
export IsaWitness.Forms.TwoRun (add_decode_pair adds_decode_pair sub_decode_pair subs_decode_pair)

end CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImm
