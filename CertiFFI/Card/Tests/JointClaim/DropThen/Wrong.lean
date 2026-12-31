/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropThen.Example
noncomputable section
namespace CertiFFI.Card.Tests.DropThen.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000

variable {base : BitVec 64} {plan : AccessPlan} {E : Env} {u v : State}

/-- No element can witness the membership required by Landing. -/
theorem empty : ¬ Landing plan E [] u v := not_named (by simp)

/-- The second instruction really is code. The problem is that the pointer names the first. -/
theorem second_is_code : { header with lands := [0x100000f4] }.landsSound = true := by decide +kernel
theorem four_later (here : v.regs._PC = dest base) :
    ¬ Landing plan E [base + BitVec.ofNat 64 0x100000f4] u v := by
  apply not_named
  rw [here, aim, List.mem_singleton]
  intro eq
  have ne : BitVec.ofNat 64 0x100000f0 ≠ BitVec.ofNat 64 0x100000f4 := by decide
  have same := congrArg (fun p => p - base) eq
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at same
  exact ne same

/-- Padding after the helper is outside both listings. -/
theorem unknown : { header with lands := [0x100000f8] }.landsSound = false := by decide +kernel

def triple (x : header.Seen) (_ : header.Held) : End header :=
  match x.replies with
  | [] => .asks ⟨0, Nat.zero_lt_one⟩ [some (x.x 0)]
  | _ :: _ => .returns ⟨3#64 * x.x 2, (), nothing, []⟩ [] [x.x 0]

/-- With x = 20 the two return values differ, even with identical free arguments. -/
theorem wrong_answer :
    let x := header.seen Example.start [Example.reply]
    ¬ exactly triple x Example.held (value x Example.held) := by
  intro x eq
  let read : End header → BitVec 64
    | .returns g _ _ => g.result
    | _ => 0
  have bad : (40#64 : BitVec 64) = 60#64 := congrArg read eq
  exact absurd bad (by decide)

/-- If free returns with the target guarded, it violates exactly the extra promise. -/
theorem guarded {v t : State} (open_ : Unguarded v (base + BitVec.ofNat 64 0x100000f0))
    (guard : UserView.el0FetchGuarded? (seeReset t) (base + BitVec.ofNat 64 0x100000f0) = some true) :
    ¬ PagesStay free.outside base header.lands v t True := by
  intro pages
  have h := pages.2 _ List.mem_cons_self open_
  rw [guard] at h
  cases h

/-- Without the promise even such a return satisfies the old register and vector obligations. -/
theorem missing {own : Own} {v t : State} :
    (free.contract () { header.caller with lands := [] } base own []).Gives v t :=
  ⟨trivial, nofun, trivial⟩

end CertiFFI.Card.Tests.DropThen.Wrong
end
