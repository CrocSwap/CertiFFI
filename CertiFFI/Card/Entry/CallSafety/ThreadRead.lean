/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Retired

/-! The one instruction that the joint claim allows beside the record that all claims share. `OwnRun` in JointClaim.lean uses it. -/

@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std

/-- The read of the thread register, `mrs xN, tpidr_el0`: these five fields, and no other instruction. -/
def ThreadRead : Listing.Op → Prop
  | .mrs ⟨o0, op1, CRn, CRm, op2, _⟩ => (o0, op1, CRn, CRm, op2) = (1#1, 3#3, 13#4, 0#4, 2#3)
  | _ => False
/-- In `s` the next instruction is the read of the thread register. It touches no memory. `Recorded` takes no such instruction, for `shape` supports no MRS; so the joint claim notes it here, and no other claim does.
The plan names it, and its word stands in the code. Only a header with a variable of the thread can use it: that programs may read the register is a premise only there (`Header.threadReadable`). -/
def AtThreadRead (plan : AccessPlan) (E : Env) (s : State) : Prop :=
  ∃ op, ThreadRead op ∧ plan s.regs._PC = some (op, 1) ∧ E.code s.regs._PC op.encode

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
