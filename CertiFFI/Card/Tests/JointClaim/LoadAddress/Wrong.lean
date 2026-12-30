/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LoadAddress.Statement
/-! A condition that no call of the program meets: x1 = 0x10001000, while `points` says that x1 is the address of `twice`, 0x10000000. The claim for load address 0 then holds for EVERY answer (`anything`).
What keeps such a statement out is the example that the certificate asks for. The two conditions agree if the file is loaded 0x1000 bytes further up, where this program never stands. So the example must stand at the load address
of which the claim speaks: with `.fixed` that is 0, and there is no certificate (`no_certificate`). -/
noncomputable section
namespace CertiFFI.Card.Tests.LoadAddress
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

def never (x : header.Seen) (_ : header.Held) : Prop := x.x 1 = 0x10001000#64

/-- What the caller promises, and the condition: at load address 0 not both. -/
theorem apart {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held} (given : header.given 0 E s own h m) (may : never (header.seen s) m) : False := by
  have here : arg 64 s 1 = 0#64 + BitVec.ofNat 64 0x10000000 := given.2.1 _ (List.mem_cons_self ..)
  have there : arg 64 s 1 = 0x10001000#64 := may
  exact absurd (here.symm.trans there) (by decide)

/-- Any answer at all can be proved from it. -/
theorem anything (stack : header.Seen → header.Held → Nat) (steps : Option (header.Seen → header.Held → Nat)) (value : header.Seen → header.Held → End header → Prop) :
    WorksJoint header () 0 never stack steps value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  exact (apart prem.2.2.2.1 prem.2.2.2.2.1).elim

/-- No example at the address at which the program stands. -/
theorem no_example {full : Bool} {used : Option Nat} {ends : Option (Fin header.exits.length)} {models : Models header.assumed} {stack : header.Seen → header.Held → Nat} {maxStack : Nat}
    {value : header.Seen → header.Held → End header → Prop} {handed : header.Seen → header.Held → List (BitVec 64 × Nat)} :
    ¬ Joint.Example header .fixed full used ends models never stack maxStack value handed := by
  rintro ⟨base, plan, E, s, own, h, m, placed, _, _, _, _, _, _, _, _, _, _, _, _, _, given, may, _⟩
  have zero : base = 0#64 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp placed.2)
  subst zero
  exact apart given may

/-- So no certificate, whatever the statement says of the answer, of returning, of the stack and of the steps. -/
theorem no_certificate {Choice : Type} {returning : Returning} {models : Choice → Models header.assumed} {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)} {stack : header.Seen → header.Held → Nat} {maxStack : Nat}
    {steps : Option (header.Seen → header.Held → Nat)} {value : Choice → header.Seen → header.Held → End header → Prop} {handed : header.Seen → header.Held → List (BitVec 64 × Nat)} :
    ¬ CertifiedJoint header .fixed returning models anyOf shifts never stack maxStack steps value handed := by
  intro c
  have r := c.returns
  cases returning with
  | back => obtain ⟨_, e⟩ := r; exact no_example e
  | onlyWithout => obtain ⟨⟨_, e⟩, _⟩ := r; exact no_example e
  | never => obtain ⟨_, _, _, e⟩ := r; exact no_example e
end CertiFFI.Card.Tests.LoadAddress
end
