/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimExits
import CertiFFI.Card.Entry.CallSafety.ReturnSite
/-! One more rule for a proof with the joint claim: a function that leaves for good by a CALL (`bl`). The compiler writes that for a function that it knows never comes back.
  `Rest.leaveCall`  the call at which the statement ends; the first instruction of the target has not run, and x30 holds the address behind the `bl`
Nothing is said about what happens behind the exit. Nothing need stand behind the `bl` in the listing. For a plain `b` see `Rest.leave` in JointClaimExits.lean. Example: Tests/JointClaim/LeaveCall. -/

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Only the BL itself must lie in the listing. -/
def callOutOK (base : BitVec 64) (t : Listing.Text) (i : Nat) (target : BitVec 64) : Bool :=
  decide (i < t.count) && wordContinuesOk (t.words i) &&
    match t.op i with
    | .bl imm => decide (Table.destination (Layout.pc base t i) imm = target)
    | _ => false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop}
  {s : State} {h : History} {out : StateSnap}
  {base target : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}

/-- Stop before executing the target. `Return.link` writes PC + 4 to x30
and keeps the snapshot's other registers, SP, flags and memory. -/
theorem callOut {u : State} (caller : Layout.Placed plan E base t width)
    (there : ∃ w, E.code target w) (good : E.Safe) (det : CodeDet E.code)
    (ok : callOutOK base t i target = true)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) :
    ∃ v, Run E 1 u v ∧ Recorded plan E scope 1 u v ∧ At E target v ∧
      atSnap s (Return.link (Layout.pc base t i) out) v := by
  simp only [callOutOK, Bool.and_eq_true] at ok
  obtain ⟨⟨fit, cont⟩, dest⟩ := ok
  have hi := of_decide_eq_true fit
  split at dest
  · rename_i imm op
    obtain ⟨w, x, d, site, placed⟩ := Return.CallRow.ofListing good
      (caller.valid i hi) op (caller.code i hi) (caller.planAt i hi) cont
      (of_decide_eq_true dest) there
    obtain ⟨v, moved, atV, bp, log⟩ := Recorded.stepBl (P := scope)
      good det site cursor placed site.cont.ne
    refine ⟨v, moved, log, atV, snap.1.trans moved.walk, ?_, bp.sp.trans snap.2.2.1,
      Return.blFlags det site cursor bp snap.2.2.2.1, ?_⟩
    · rw [bp.gpr, snap.2.1, cursor.1]
      apply Vector.ext
      intro j hj
      simp [Return.link, linked, Vector.setIfInBounds, Array.setIfInBounds]
      <;> rfl
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame q]
      exact snap.2.2.2.2 q hq
  · cases dest

/-- Discharge the exit condition in the state reached by BL. -/
theorem Rest.leaveCall (caller : Layout.Placed plan E base t width)
    (there : ∃ w, E.code target w) (good : E.Safe) (det : CodeDet E.code)
    (ok : callOutOK base t i target = true)
    (post : ∀ v, At E target v → LowFloats s v →
      atSnap s (Return.link (Layout.pc base t i) out) v → Done h v) :
    Rest plan E scope fars Done s h (Layout.pc base t i) out lands := by
  intro u sofar here snap
  obtain ⟨v, moved, log, atV, after⟩ := callOut (scope := scope) caller there good det ok here snap
  exact .own (t := v) ⟨moved, .inl log⟩ (.done (post v atV (low_trans sofar.floats (low_run moved)) after))

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
