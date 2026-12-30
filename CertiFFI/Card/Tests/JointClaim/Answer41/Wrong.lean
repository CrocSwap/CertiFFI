/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Answer41.Proof
/-! WRONG CASE for an assumed function that may end the program (`mayEnd`): `answer41` in docs/by-hand/examples/node_must.c calls `xmalloc` and answers 41. A statement that says 42 can't be proved this way, although `xmalloc` may end the program:
the claim asks for the answer at EACH return of `xmalloc`, there x0 is 41 at the end, and no end that says 42 holds (`not_42`). `works` in Proof.lean is the same statement with 41, and it is proved.
NOT PROVED here: that the claim with 42 is false. That needs a call in which `xmalloc` comes back. -/
noncomputable section
namespace CertiFFI.Card.Tests.Answer41.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000

/-- As `value`, with 42. -/
def value42 (_ : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨42#64, (), nothing, [⟨p, List.replicate 16 none⟩]⟩

/-- Behind every return of `xmalloc`, whatever it left in the registers: the last three instructions leave 41 in x0. -/
theorem leaves_41 (w : StateSnap) (fp lr : BitVec 64) : (Steps.answer41.path1.out image w fp lr).g[0] = 41#64 := by
  have g : (Steps.answer41.path1.out image w fp lr).g = ((w.g.setIfInBounds 0 41#64).setIfInBounds 29 fp).setIfInBounds 30 lr := by
    unfold Steps.answer41.path1.out Steps.answer41.path1.after5 Steps.answer41.path1.after4
    rw [fortyone]
  rw [g]
  simp

/-- What the claim asks at an end with 41 in x0 is false for every end that `value42` allows. -/
theorem refused_42 {s t : State} {own : Own} {m : header.Held} {n : Nat} {all : List Area} {hs : List (BitVec 64 × Nat)} {h : History} {e : End header} {x : header.Seen}
    (x0 : t.regs.gpr[0] = 41#64) (says : value42 x m e) : ¬ header.Holds 0 s own m n all hs h t e := by
  obtain ⟨p, _, rfl⟩ := says
  rintro ⟨g, V, _, at_, _, _, answer, _⟩
  have same : t.regs.gpr = g := at_.2.1
  have : (reg 64 g 0 : BitVec 64) = 42#64 := answer
  rw [← same] at this
  simp only [reg] at this
  exact absurd (x0.symm.trans this) (by decide)

/-- Both together: `xmalloc` came back and left `w`; the last three instructions ran, and the `ret` changes no register. No end that `value42` allows holds there. So the word on `xmalloc` hides no wrong answer. -/
theorem not_42 {w : StateSnap} {fp lr : BitVec 64} {s t : State} {own : Own} {m : header.Held} {n : Nat} {all : List Area} {hs : List (BitVec 64 × Nat)} {h : History} {x : header.Seen}
    (ran : t.regs.gpr = (Steps.answer41.path1.out image w fp lr).g) : ¬ ∃ e, value42 x m e ∧ header.Holds 0 s own m n all hs h t e :=
  fun ⟨_, says, holds⟩ => refused_42 (by rw [ran]; exact leaves_41 w fp lr) says holds

/-- It is the number that is refused, not the form: the true statement is proved, with the same word on `xmalloc`. -/
theorem right : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4688) none value := works
theorem the_word_is_there : header.assumed.map (·.says.mayEnd) = [true] := rfl

#print axioms leaves_41
#print axioms refused_42
#print axioms not_42
#print axioms right
end CertiFFI.Card.Tests.Answer41.Wrong
end
