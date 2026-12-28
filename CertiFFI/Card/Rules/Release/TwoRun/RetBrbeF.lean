/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunRetBrbeF
public import IsaWitness.Release.Export.TwoRunRetBrbeFDefs
public import IsaWitness.Release.Export.TwoRunRetWordP
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep

/-!
# `Release.TwoRun.RetBrbeF`: RET's decode pair with BRBE absent, not off (D2049 (2), option (b))

`RetOff` pairs RET's branch-profiling calls at `ProfOffInv = ProfInv ∧ SpeOffR ∧ BrbeOffR`.
`BrbeOffR` includes `MDCR_EL3.SBRBE = 0`, a register value no chip or OS premise fixes. This file
pairs RET at `ProfOffInvF = ProfInv ∧ SpeOffR ∧ featureAt FEAT_BRBE = false` instead. The chip
premise `CycleInterruptEntryConfig` (via `EntryLivenessConfig`) gives `FEAT_BRBE = false`.

The guard is the model's. `BranchTo`'s profiling tail calls `BRBEBranch` only under
`HaveBRBExt () && <branch kind>` (`ArmFull/Fn/M0240.lean:160-168`), and `HaveBRBExt () =
IsFeatureImplemented FEAT_BRBE` (`ArmFull/Fn/M0144.lean:647-648`). The form inventory states that
tail as `Forms.Branch.profileTarget`: `testRegs (featureAt · .FEAT_BRBE && recordsBranch kind)`
around the `brbeBranch` call (`Forms/Common/Data1.lean`). Under `FEAT_BRBE = false` that test is
false in both runs (`QuietPBS.testF`), so the `BRBEBranch` call is never reached and needs no
pairing, whatever `SBRBE` holds.

* `QuietPBS`: `QuietPB` whose profiling calls are only `SPEBranch` (`SpeProf`).
* `pair_quietPBS`: `pair_quietPB` from the SPE pairing `SpeProfilePair` alone.
* `speProfilePair_off`: `SpeProfilePair` from `SpeOffR` (the SPE half of
  `branchProfilePair_profOff`).
* `quietPBS_profileTarget`: the BRBE test is false (`testF`) under `FEAT_BRBE = false`.
  `not_quietPBS_profileTarget` is the plant: with one invariant state where `FEAT_BRBE = true`,
  no `QuietPBS` derivation of a RET tail exists, so the guard is load-bearing.
* `sret_decode_pair_offPF`, `ret_decodeExecute_spair_offSRPF`, `retWord_spairPF`: the RET pairs
  of `RetPrecise`/`RetWordP` at `ProfOffInvF`, with the closure record `RetStepInvF`.
* `RetStepInvF.of_parts`: `RetStepInv.of_parts` with `featureAt FEAT_BRBE = false` in place of
  `BrbeOffR`.

Add-only: the `BrbeOffR` route is unchanged.
-/

open IsaWitness.Release.TwoRun.RetBrbeF (QuietPBS SpeProfilePair)
open IsaWitness.Release.TwoRun.RetBrbeF.QuietPBS (profile test testF testT)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
open CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

section rules
variable {er : Event → Event} [A : Facts]

end rules

section quiet
variable {I : Regs → Prop} (hB : ∀ r, I r → featureAt r .FEAT_BRBE = false)
include hB

end quiet

/-- **Plant.** The BRBE guard is load-bearing: if one invariant state has `FEAT_BRBE`, no
`QuietPBS` derivation of a taken RET tail exists. Its BRBE test is not false there, and the call
behind it is `BRBEBranch`, not an SPE call. -/
theorem not_quietPBS_profileTarget {I : Regs → Prop} (s : State) (hs : I s.regs)
    (hb : featureAt s.regs .FEAT_BRBE = true) (target address : BitVec 64) (conditional : Bool) :
    ¬ QuietPBS I (Impl.Forms.Branch.profileTarget target address .BranchType_RET conditional) := by
  intro h
  -- the two inversions go through the recursor: the card's vocabulary has no `casesOn` of a proposition
  let callM : Prog → Prop := fun
    | .call c _ => ∀ s, IsaWitness.Release.TwoRun.RetBrbeF.SpeProf (c s)
    | _ => True
  let testM : Prog → Prop := fun
    | .test c t _ => (∀ s : State, I s.regs → c s = false) ∨ QuietPBS I t
    | _ => True
  have call : ∀ {p}, QuietPBS I p → callM p := fun q => by
    refine QuietPBS.rec (motive := fun p _ => callM p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q <;> intros <;>
      first | exact True.intro | assumption
  have branch : ∀ {p}, QuietPBS I p → testM p := fun q => by
    refine QuietPBS.rec (motive := fun p _ => testM p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q <;> intros <;>
      first | exact True.intro | exact Or.inl (by assumption) | exact Or.inr (by assumption)
  dsimp only [Impl.Forms.Branch.profileTarget, IsaWitness.Std.SimdAccess.testRegs,
    Impl.SimdAccess.testRegs] at h
  have no : ∀ {α} {c : State → Call α} {k}, QuietPBS I (.call c k) → IsaWitness.Release.TwoRun.RetBrbeF.SpeProf (c s) := fun q => call q s
  rcases branch h with hc | ht
  · have := hc s hs
    simp only [hb, Bool.true_and] at this
    exact absurd this (by decide)
  · exact absurd (no ht) Bool.false_ne_true

section frames
variable [A : Facts] [IsaWitness.ModelIface.Step.StepFacts]

variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

variable {er : Event → Event} [IsaWitness.ModelIface.ModelFacts.ForArch]

end frames

section precise
variable {er : Event → Event} [A : Facts] {L : Lab} (hI : ∀ r, L.inv r → ProfInv r)
    (hB : ∀ r, L.inv r → featureAt r .FEAT_BRBE = false)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ retWritesP, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : SpeProfilePair er L)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ L.pub)
include hI hB hclosed hinv hcall hbr

end precise

section decode
variable {er : Event → Event} [A : Facts]
variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

end decode

/-! ## The closure record and E-ret with BRBE absent -/

section word
variable {I : State → Prop}

variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

end word

end CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
