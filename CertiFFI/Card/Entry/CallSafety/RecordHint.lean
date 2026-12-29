/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StepPrfm
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.Finish

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

structure Site (plan : AccessPlan) (E : Env) (pc next : BitVec 64) (op : Listing.Op) (d : Nat) : Prop where
  good : E.Safe
  det : CodeDet E.code
  mem : E.code pc op.encode
  after : ∃ w, E.code next w
  hw : Continues op.encode
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true
  inc : pc + 4 = next
  cf : classifyForm op.encode = some op.form
  row : plan pc = some (op,d)

variable {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {op : Listing.Op}
  {scope : BitVec 64 → Prop} {s : State} {x : StateSnap}

theorem noData {P Q : State → Prop} (h : Site plan E pc next op 1)
    (sh : shape op = .noData) (step : Timed 1 E pc next P Q) :
    RecordedContractN plan E scope 1 pc next P Q := by
  intro a atPC pre
  obtain ⟨b,_,path,atNext,post⟩ := step a atPC pre
  exact ⟨b,path,atNext,post,Recorded.noData path h.det atPC h.mem h.row h.hw.ne h.nr sh⟩

theorem prfmImm (f : LoadStore.PrfmImm.Fields) (h : Site plan E pc next (.more (.prfmImm f)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s x) (atSnap s x) := by
  obtain ⟨_,after⟩ := h.after
  exact noData h rfl (stepPrfmImmTimed h.good h.det h.mem after h.hw h.nr h.inc f h.cf rfl)

theorem prfmReg (f : LoadStore.PrfmReg.Fields) (h : Site plan E pc next (.more (.prfmReg f)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s x) (atSnap s x) := by
  obtain ⟨_,after⟩ := h.after
  exact noData h rfl (stepPrfmRegTimed h.good h.det h.mem after h.hw h.nr h.inc f h.cf rfl)

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
