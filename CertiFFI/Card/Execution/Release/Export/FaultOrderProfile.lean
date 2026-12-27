/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults
public import CertiFFI.Card.Execution.Release.Export.ProfileOrdered

/-! # User D1167: Full `ProfileOrder` + `CallArgs @FaultArg` for Exclusive (303) & Ordered (315) -/

open IsaWitness.Release.Export.Faults (FaultArg)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.Faults
open CertiFFI.Card.Execution.Release.Export.Profile

namespace CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
set_option autoImplicit false

private theorem faultArg_of_ne_take {α : Type} (s : State) (c : Call α)
    (hne : c.kind ≠ .takeException) : FaultArg s c := by
  cases c with
  | exc e =>
    cases e with
    | takeException _ _ _ _ => exact absurd rfl hne
    | _ => trivial
  | _ => trivial

/-- Any program whose calls exclude `.takeException` satisfies `Prog.CallArgs @FaultArg G`
universally for all `G`. -/
theorem callArgs_faultArg_of_noTake {ks : List CallKind}
    (hno : CallKind.takeException ∉ ks) {p : Prog} (hc : p.Calls ks) :
    ∀ G, p.CallArgs @FaultArg G := by
  induction hc with
  | done => intro _; trivial
  | raise => intro _; trivial
  | setRegs _ ih => intro _; exact ih _
  | bump _ ih => intro _; exact ih _
  | skip _ ih => intro _; exact ih _
  | peek _ ih => intro _ v; exact ih v _
  | choose _ ih => intro _ v; exact ih v _
  | test _ _ ih1 ih2 => intro _; exact ⟨ih1 _, ih2 _⟩
  | call hmem _ ih =>
    intro _
    exact ⟨fun s _ => faultArg_of_ne_take s _ (fun h => hno (h ▸ hmem s)),
      fun v => ih v _⟩

/-- Every form in a `CheckedProfile` family satisfies `ProfileOrder` (`ErrorQuiet`) and
universal `CallArgs @FaultArg` on all cases. -/
theorem faultOrder_of_checkedProfile {fs : List Form}
    (h : CheckedProfile fullInventory fs) :
    ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w →
      (∀ k ∈ w.effects.calls, k ∉ censusExcludedCalls) ∧
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
        ProfileOrder (cs.prog real x) ∧
        ∀ G, (cs.prog real x).CallArgs @FaultArg G := by
  intro f hf w hw
  obtain ⟨hExcl, hNoTake, hOrd⟩ := h f hf w hw
  refine ⟨hExcl, hNoTake, fun cs hcs real _ x => ⟨hOrd cs hcs real x, ?_⟩⟩
  exact callArgs_faultArg_of_noTake hNoTake (w.effects.calls_ok cs hcs real x)

/-- **D1167 `ExclusiveFaultOrder` (Row 303)**: full `ProfileOrder` (`ErrorQuiet`) and universal
`CallArgs @FaultArg` on all 16 exclusive load and store forms (`formsExclusive`). -/
theorem exclusiveFaultOrder [IsaWitness.ModelIface.ModelFacts.ForArch] :
    ∀ f ∈ formsExclusive, ∀ w : FormWitness f, fullInventory f = some w →
      (∀ k ∈ w.effects.calls, k ∉ censusExcludedCalls) ∧
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
        ProfileOrder (cs.prog real x) ∧
        ∀ G, (cs.prog real x).CallArgs @FaultArg G :=
  faultOrder_of_checkedProfile checkedExclusive

/-- **D1167 `OrderedFamilies` (Row 315)**: full `ProfileOrder` (`ErrorQuiet`) and universal
`CallArgs @FaultArg` on all 26 RCpc and release-acquire load and store forms (`formsOrdered`). -/
theorem orderedFamiliesFaultOrder [IsaWitness.ModelIface.ModelFacts.ForArch] :
    ∀ f ∈ formsOrdered, ∀ w : FormWitness f, fullInventory f = some w →
      (∀ k ∈ w.effects.calls, k ∉ censusExcludedCalls) ∧
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
        ProfileOrder (cs.prog real x) ∧
        ∀ G, (cs.prog real x).CallArgs @FaultArg G :=
  faultOrder_of_checkedProfile checkedOrdered

end CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
