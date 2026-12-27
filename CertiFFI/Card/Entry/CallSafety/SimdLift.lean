/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVectorOf
public import CertiFFI.Card.Entry.CallSafety.SimdFinish
public import CertiFFI.Card.Entry.CallSafety.SimdReadAppend

/-! For the step proofs that `paths` writes for a function with vector registers. The way between two vector instructions is proved
as in every other function. `Contract.lift` adds that this way leaves the vector registers alone and vector instructions enabled.
Then it can be joined with the steps of the vector instructions (`Contract.seq`). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Claim.Memory
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

/-- `h` holds for every plan with this listing, so also for the plan that has only this listing. So the way visits only instructions that `ok`
has checked. -/
theorem Contract.lift {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base pc next : BitVec 64} {text : Listing.Text} {width : Nat → Nat}
    {n : Nat} {s : State} {a z : StateSnap} (l : Layout.Placed plan E base text width)
    (ok : ((List.range text.count).all fun i => keepsVectors (text.op i)) = true)
    (h : ∀ plan, Layout.Placed plan E base text width → RecordedContractN plan E scope n pc next (atSnap s a) (atSnap s z)) (v : IsaWitness.Std.Simd.Bank) :
    Contract plan E scope n pc next (Simd.atSnap s ⟨a, v⟩) (Simd.atSnap s ⟨z, v⟩) := by
  intro u start pre
  let f : Claim.Code := ⟨base, text, width⟩
  have all : vectorsKept [f] = true := by
    unfold vectorsKept
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact ok
  have here : Claim.Loaded plan E [f] := l
  obtain ⟨t, run, stop, out, log⟩ := h (onlyIn [f] plan) (loaded_onlyIn here) u start pre.1
  exact ⟨t, .ofScalar run (recorded_wider log), stop, out, (show IsaWitness.Std.Simd.bank t = IsaWitness.Std.Simd.bank u from funext run.vec).trans pre.2.1,
    enabledRecorded log (kept_onlyIn here all) pre.2.2⟩

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
