/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimExits
/-! One more rule for a proof with the joint claim: the statement ends AT a BRK of the function itself (`traps` in the header). The BRK has not run.
  `Rest.trap`  the place of the BRK, for a path that `paths --trap N` lets end there
  `TrapAt.of`  that a BRK stands there, from the listing
Nothing is said about what happens when the BRK is carried out. Example: Tests/JointClaim/TrapNext. -/

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop}
  {s : State} {h : History} {out : StateSnap} {place : BitVec 64}

/-- The run stands at the BRK: the statement ends here. -/
theorem Rest.trap (post : ∀ v, At E place v → LowFloats s v → atSnap s out v → Done h v) :
    Rest plan E scope fars Done s h place out lands := by
  intro u sofar here snap
  exact .done (post u here sofar.floats snap)

/-- Instruction `i` is a BRK, and the exit stands there. -/
def trapOK (c : Code) (i imm : Nat) (place : BitVec 64) : Bool :=
  decide (i < c.text.count) && decide (Layout.pc c.pc c.text i = place) &&
    match c.text.op i with | .more (.brk x) => x.imm16.toNat == imm | _ => false

theorem Header.TrapAt.of {H : Header} {base : BitVec 64} {e : Exit} {i imm : Nat}
    (ok : trapOK (H.code base) i imm (e.start base) = true) : H.TrapAt base e := by
  simp only [trapOK, Bool.and_eq_true] at ok
  obtain ⟨⟨fit, there⟩, op⟩ := ok
  split at op
  · rename_i x eq
    exact ⟨i, x.imm16, of_decide_eq_true fit, of_decide_eq_true there, eq⟩
  · cases op

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
