/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.CallOwn.Example
import CertiFFI.Card.Tests.JointClaim.CallOwn.LostPaths
import CertiFFI.Card.Entry.CallSafety.LibraryOwn
import OSWitness.Standard.V1CallLinuxDefs
/-! WRONG CASES for a call through a register of a function that Lean knows. Each is refused for the reason that its name says.
1. `far_call` in call_own.c is the same function, but its `blr` goes to the second instruction of the helper. With the header of `call_own` its call is no step of the claim.
2. `lost` (lost.c) is a helper that overwrites x30 before its `ret`: `add x0, x0, x0; mov x30, x0; ret`. `Rest.retOwn` asks that x30 holds the address behind the `blr`, and there it doesn't.
In general: `not_back`. -/
noncomputable section
namespace CertiFFI.Card.Tests.CallOwn.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000

/-- `far_call` stands at 0x1000080c, its `adr` at 0x10000814. objdump shows the word 100000d0 there. -/
def farTarget : BitVec 64 := 0x10000814#64 + AddressRelative.displacement false (AddressRelative.Adr.operands ⟨0, 6, 16⟩)
theorem far_word : AddressRelative.Adr.encode ⟨0, 6, 16⟩ = 0x100000d0#32 := by decide +kernel
theorem second_instruction : farTarget = 0x10000828#64 + 4#64 := by decide +kernel
theorem call_too_far {plan : AccessPlan} {E : Env} {u v : IsaWitness.Std.State} (here : v.regs._PC = farTarget) : ¬ Landing plan E [0x10000828#64] u v :=
  not_named (by rw [here]; decide +kernel)

/-- If x30 holds another address of our code than the one behind the `blr`, the `ret` goes there, and not behind the `blr`. -/
theorem not_back {plan : AccessPlan} {E : Env} {s u v : IsaWitness.Std.State} {pc other target : BitVec 64} {out : StateSnap} (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc)
    (there : ∃ w, E.code other w) (lr : out.g[30] = other) (differs : other ≠ target) (here : At E pc u) (snap : atSnap s out u) (one : Run E 1 u v) : ¬ At E target v := fun back => by
  obtain ⟨w, moved, at_, _⟩ := Return.internal (scope := fun _ => True) good det ret there here snap lr
  obtain ⟨xs, _, _, p, hx, _⟩ := one.path 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨ys, _, _, q, hy, _⟩ := moved.path 0 (OSWitness.Standard.v1QuietK 0 0)
  have same : v = w := Claim.Library.Own.same_end p q (hx.trans hy.symm)
  exact differs (at_.1.symm.trans ((congrArg (·.regs._PC) same).symm.trans back.1))
/-- What `lost` leaves in x30: its answer. -/
theorem x30_lost (b : StateSnap) : (Lost.Steps.lost.path0.out Lost.image b).g[30] = b.g[0] + b.g[0] := by
  change ((b.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr b.g)).1).setIfInBounds 30
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 30⟩)) (IsaWitness.Release.Export.KitL1.onGpr
      (b.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr b.g)).1))).1)[30] = _
  rw [Vector.getElem_setIfInBounds_self]
  generalize sum : (AddSubShift.result false false (⟨1, 0, 0, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr b.g)).1 = y
  have value : y = b.g[0] + b.g[0] := by
    rw [← sum]
    refine (Scalar.addLslX b.g 0#5 0#5 0#5 0#6 (by decide) (by decide)).trans ?_
    exact congrArg (b.g[0] + ·) (BitVec.shiftLeft_zero _)
  change (0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G 0#5 (b.g.setIfInBounds 0 y) <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 _ 0#5 (by decide), BitVec.zero_or, ← value]
  exact Vector.getElem_setIfInBounds_self ..
/-- In the call of Example.lean x0 is 20. With `lost` in the place of `twice` x30 is 40 at the `ret`, not the address behind the `blr`: what `Rest.retOwn` asks is false. -/
theorem lost_does_not_come_back (b : StateSnap) (twenty : b.g[0] = 20#64) : (Lost.Steps.lost.path0.out Lost.image b).g[30] ≠ Steps.call_own.site image 4 := by
  rw [x30_lost, twenty]; decide +kernel

/-- The certificate's header is accepted; one that names the second instruction, too (`second_is_a_place`), for it is an instruction of the helper: there the landing decides, not the header. One that names a place inside it is not. -/
theorem right : header.sound 16 = true := result.sound
theorem second_is_a_place : { header with lands := [0x1000082c] }.landsSound = true := by decide +kernel
theorem inside_an_instruction : { header with lands := [0x1000082a] }.landsSound = false := by decide +kernel
/-- Without `twice` among the known codes its address is no place in the code. -/
theorem unknown_helper : { header with reaches := fun _ => [] }.landsSound = false := by decide +kernel
end CertiFFI.Card.Tests.CallOwn.Wrong
end
#print axioms CertiFFI.Card.Tests.CallOwn.Wrong.call_too_far
#print axioms CertiFFI.Card.Tests.CallOwn.Wrong.lost_does_not_come_back
#print axioms CertiFFI.Card.Tests.CallOwn.Wrong.not_back
