/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RecordStructure

/-! LD1 to LD4 and ST1 to ST4, for the files that `paths` writes: the steps of RecordStructure.lean with the number of bytes as a plain number.
The bytes from the address on are one block, and the step counts all of them as touched. Nothing says that the processor touches them in one piece. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Release.Export.TwoRunStepParts.Structure
set_option autoImplicit false
set_option maxRecDepth 20000

variable {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {op : Listing.Op} {scope : BitVec 64 → Prop} {s : State} {x : Snap}
  {rn : BitVec 5} {post : Option (BitVec 5)} {sz : StructureSize} {ps : List Part} {N : Nat}

/-- What the kernel computes about the word. -/
def structureOk (op : Listing.Op) : Bool :=
  SimdRecord.wordOk op && decide (classifyForm op.encode = some op.form)

theorem structureSite (good : E.Safe) (det : OpStep.CodeDet E.code) (row : plan pc = some (op, 1)) (mem : E.code pc op.encode)
    (after : ∃ w, E.code next w) (inc : pc + 4 = next) (ok : structureOk op = true) :
    Site plan E pc next op 1 ∧ IsaWitness.Std.Simd.KeepsControls op.encode := by
  unfold structureOk at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨c, n, k⟩ := SimdRecord.Site.word (plan := plan) ⟨good, det, row, mem, after, inc, ok.1⟩
  exact ⟨⟨good, det, mem, after, c, n, inc, ok.2, row⟩, k⟩

/-- The registers after a load of the `N` bytes `d`: part number `j` of `ps` gets the bytes from `j` times the size of an element on. With `post` the
address register moves, by that register, or by `N` for register 31. -/
def loaded (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (ps : List Part) (d : BitVec (N * 8)) : Snap :=
  loadResult x rn post sz ps fun j => d.extractLsb' (8 * (j * sz.lane.bytes)) (sz.lane.bytes * 8)

theorem loadSized (size : ps.length * sz.lane.bytes = N)
    (step : SpanAt scope (address x rn) (ps.length * sz.lane.bytes) 1 → ∀ d : BitVec (ps.length * sz.lane.bytes * 8),
      OpStep.ReadOK s x.core.V (address x rn) (ps.length * sz.lane.bytes) d →
      SimdRecord.Contract plan E scope 1 pc next (atSnap s x) (atSnap s (loadResult x rn post sz ps (chunks sz ps.length d))))
    (d : BitVec (N * 8)) (span : SpanAt scope (address x rn) N 1) (perm : OpStep.ReadOK s x.core.V (address x rn) N d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x) (atSnap s (loaded x rn post sz ps d)) := by
  subst size
  exact step span d perm

theorem storeSized (size : ps.length * sz.lane.bytes = N)
    (step : SpanAt scope (address x rn) (ps.length * sz.lane.bytes) 1 → CallSafety.Access.WriteGrant E s (address x rn) (ps.length * sz.lane.bytes) →
      SimdRecord.Contract plan E scope 1 pc next (atSnap s x) (atSnap s (storeResult x rn post sz ps)))
    (span : SpanAt scope (address x rn) N 1) (perm : CallSafety.Access.WriteGrant E s (address x rn) N) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x) (atSnap s (storeResult x rn post sz ps)) := by
  subst size
  exact step span perm

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
