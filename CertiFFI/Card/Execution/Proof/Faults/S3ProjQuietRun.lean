/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Faults.S3ProjQuietRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.RunOK
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection

/-! # User Lane L5B (`M3`): `S3ProjQuietRun` — generic `PreGuard` run (D1124) -/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Cycle.Proof.User.Effects

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- Widening the read set: `ViewQuietTS` at a superset implies it at the subset. -/
theorem viewQuietTS_mono {R R' : List Loc} {Term : ∀ {α : Type}, Call α → Prop}
    (h : ∀ r ∈ R, r ∈ R') : ∀ p : Prog, p.ViewQuietTS R' Term → p.ViewQuietTS R Term := by
  intro p
  induction p with
  | done => intro _; trivial
  | setRegs _ _ _ ih =>
    intro hp
    rcases hp with ⟨hd, hk⟩ | hl
    · exact Or.inl ⟨fun r hr => hd r (h r hr), ih hk⟩
    · exact Or.inr hl
  | bump _ _ ih => exact ih
  | skip _ _ ih => exact ih
  | peek _ _ ih => exact fun hp v => ih v (hp v)
  | choose _ _ _ ih => exact fun hp v => ih v (hp v)
  | test _ _ _ iht ihe => exact fun hp => ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih =>
    intro hp
    rcases hp with ⟨hnt, hk⟩ | hl
    · exact Or.inl ⟨hnt, fun v => ih v (hk v)⟩
    · exact Or.inr hl
  | raise _ => intro _; trivial

end CertiFFI.Card.Execution.Proof.Faults
