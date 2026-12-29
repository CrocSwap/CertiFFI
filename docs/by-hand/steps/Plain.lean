/- SPDX-License-Identifier: Apache-2.0 -/
/- Single steps in plain words, joined with their record of accesses. Page: One proved step for each instruction.
   u64 five(struct box *s, u64 k) { return s->b + k; }     ldr x0,[x0,#8] ; add x0,x1,x0 ; ret -/
module
public import OpenDoor.five.Paths
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

@[expose] public section

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open OpenDoor.five OpenDoor.five.Steps.five
set_option autoImplicit false
namespace Plain

/-- `ldr x0, [x0, #8]`: x0 becomes the 8 bytes `d` that lie at x0 + 8. -/
theorem ldr (img : Image) (t : StateSnap) (d : BitVec 64) :
    path0.out img t d = { t with g := t.g.setIfInBounds 0 d } := by
  unfold path0.out path0.after0
  exact congrArg (fun v => ({ t with g := t.g.setIfInBounds 0 v } : StateSnap)) (Transfer.loadX d)

/-- `add x0, x1, x0`: x0 becomes x1 + x0. -/
theorem add (img : Image) (t : StateSnap) :
    path1.out img t = { t with g := t.g.setIfInBounds 0 (t.g[1] + t.g[0]) } := by
  unfold path1.out path1.after1
  exact congrArg (fun v => ({ t with g := t.g.setIfInBounds 0 v } : StateSnap))
    ((Scalar.addLslX t.g 0 1 0 0 (by decide) (by decide)).trans (by simp))

/-- Both steps after one another: 2 steps, x0 = k + field b, and the record of what was read is kept. -/
theorem both {img : Image} {plan : AccessPlan} {E : Env} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d : BitVec 64)
    (span : SpanAt P (baseOf t.g t.sp 0 + BitVec.ofInt 64 8) 8 8)
    (perm : ReadOK s t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 8) 8 d) :
    RecordedContractN plan E P (1 + 1) (site img 0) (site img 2) (atSnap s t)
      (atSnap s { t with g := t.g.setIfInBounds 0 (t.g[1] + d) }) := by
  have one := path0.body l good det s P t d span perm
  have two := path1.body l good det s P (path0.out img t d)
  rw [add, ldr] at two
  rw [ldr] at one
  have same : ({ t with g := (t.g.setIfInBounds 0 d).setIfInBounds 0 ((t.g.setIfInBounds 0 d)[1] + (t.g.setIfInBounds 0 d)[0]) } : StateSnap)
      = { t with g := t.g.setIfInBounds 0 (t.g[1] + d) } := by
    have g1 : (t.g.setIfInBounds 0 d)[1] = t.g[1] := Scalar.kept t.g (by decide) (by decide) d
    have g0 : (t.g.setIfInBounds 0 d)[0] = d := Scalar.written t.g (by decide) rfl d
    rw [g1, g0]
    congr 1
    ext i hi
    simp only [Vector.getElem_setIfInBounds]
    split <;> rfl
  exact one.seq (same ▸ two)

end Plain
#print axioms Plain.both
