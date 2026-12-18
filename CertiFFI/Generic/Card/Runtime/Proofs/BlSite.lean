/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CallRule
public import CertiFFI.Generic.Card.Runtime.Proofs.HeapNonVacuity

@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
open IsaWitness.Release.Export.CallRule
set_option autoImplicit false

/-- A reservation specialized to one BL site adds no new obligation to the caller.
The existing entry proof already supplies the link register at the target. -/
theorem blEntry_at_site {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {Resv : CallViewW → Nat → Prop} {site target : VA} {C : CallContractW σ} {g : σ} {s : St}
    (pc : (proj s).pc = site) (ent : BlEntryW step proj Resv target C g s) :
    BlEntryW step proj (fun v n => Resv v n ∧ v.gpr 30 = site + 4) target C g s := by
  intro u hstep ht
  obtain ⟨entry, same⟩ := ent u hstep ht
  obtain ⟨ep, lr, sp, reserve, pre⟩ := callEntryW_unfold entry
  have link : (proj u).gpr 30 = site + 4 := by rw [lr, pc]
  have atSite := And.intro ep (And.intro lr (And.intro sp (And.intro (And.intro reserve link) pre)))
  exact ⟨atSite, same⟩

end CertiFFI.Generic.Runtime
end
