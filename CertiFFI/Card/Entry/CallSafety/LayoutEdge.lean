/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Layout
public import CertiFFI.Card.Entry.CallSafety.ReturnSite

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Resolve the signed displacement at the loaded instruction. The next
instruction must be in the caller, even if another listing is contiguous. -/
def callOK (base : BitVec 64) (t : Listing.Text) (i : Nat) (target : BitVec 64) :=
  decide (i+1 < t.count) && wordContinuesOk (t.words i) &&
    match t.op i with
    | .bl imm => decide (Table.destination (pc base t i) imm = target)
    | _ => false

def retOK (t : Listing.Text) (i : Nat) :=
  decide (i < t.count) && match t.op i with
    | .ret ⟨rn⟩ => decide (rn = 30#5)
    | _ => false

variable {plan : AccessPlan} {E : Region.Env} {base childBase : BitVec 64}
  {t childText : Listing.Text} {width childWidth : Nat → Nat} {i : Nat}

theorem checkedCall (caller : Placed plan E base t width)
    (child : Placed plan E childBase childText childWidth)
    (good : E.Safe)
    (ok : callOK base t i (childBase + childText.entry) = true)
    (live : 0 < childText.count) :
    Return.CallRow plan E (pc base t i) (childBase + childText.entry) ∧
      ∃ w, E.code (pc base t i + 4#64) w := by
  simp only [callOK, Bool.and_eq_true] at ok
  obtain ⟨⟨fit,continues⟩,target⟩ := ok
  have fits := of_decide_eq_true fit
  have hi := Nat.lt_trans (Nat.lt_succ_self i) fits
  refine ⟨?_, caller.resume fits⟩
  split at target
  · rename_i imm op
    exact Return.CallRow.ofListing good (caller.valid i hi) op
      (caller.code i hi) (caller.planAt i hi) continues (of_decide_eq_true target) (child.start live)
  · contradiction

theorem checkedRet (callee : Placed plan E base t width)
    (ok : retOK t i = true) : Return.RetRow plan E (pc base t i) := by
  simp only [retOK, Bool.and_eq_true] at ok
  obtain ⟨fit,reg⟩ := ok
  have hi := of_decide_eq_true fit
  split at reg
  · rename_i rn op
    have eq : rn = 30#5 := of_decide_eq_true reg
    subst rn
    exact Return.RetRow.ofListing (callee.valid i hi) op (callee.code i hi) (callee.planAt i hi)
  · contradiction

end CertiFFI.Card.Entry.CallSafety.Layout
end
