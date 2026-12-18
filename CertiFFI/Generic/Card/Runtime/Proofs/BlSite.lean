/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CallRule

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
  obtain ⟨⟨ep, lr, sp, reserve, pre⟩, same⟩ := ent u hstep ht
  exact ⟨⟨ep, lr, sp, ⟨reserve, by rw [lr, pc]⟩, pre⟩, same⟩

end CertiFFI.Generic.Runtime
end
