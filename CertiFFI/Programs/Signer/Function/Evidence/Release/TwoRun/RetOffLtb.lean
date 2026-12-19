/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.TwoRunReturn

/-! The signer form set preserves disabled branch recording. -/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-- Every card form's write set (tight where the declared one lists `PSTATE.EL`) avoids
`brbeLocs`. -/
theorem card_writes_avoid_brbe :
    (∀ w ∈ addWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ subWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ andWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ bicWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ ornWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ orrWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ ubfmWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.data.writes, ∀ l ∈ brbeLocs,
      w.overlaps l = false) ∧
    (∀ w ∈ retWritesP, ∀ l ∈ brbeLocs, w.overlaps l = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩


end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
