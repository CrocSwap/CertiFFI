/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RecordHint
public import CertiFFI.Card.Entry.CallSafety.StepStructure
public import CertiFFI.Card.Entry.CallSafety.SimdGrants

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Release.Export.TwoRunStepParts.Structure
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- Exact byte offsets for the sequence of equal-sized transfers. -/
theorem coverage (n b i : Nat) (pos : 0 < b) :
    i < n * b ↔ ∃ j < n, ∃ k < b, i = j * b + k := by
  constructor
  · intro hi
    refine ⟨i / b,(Nat.div_lt_iff_lt_mul pos).mpr hi,i % b,Nat.mod_lt _ pos,?_⟩
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  · rintro ⟨j,hj,k,hk,rfl⟩
    have bound := Nat.mul_le_mul_right b hj
    rw [Nat.succ_mul] at bound
    omega

variable {E : Env} {s : State} {b : BitVec 64} {n : Nat} {V : Bytes}
theorem reads (sz : StructureSize) (n : Nat) {d : BitVec (n * sz.lane.bytes * 8)}
    (rd : OpStep.ReadOK s V b (n * sz.lane.bytes) d) :
    readsFor s V b sz n 0 (chunks sz n d) := by
  intro j hj
  have fit := Nat.mul_le_mul_right sz.lane.bytes hj
  rw [Nat.succ_mul] at fit
  have normal : CallSafety.Access.Normal s b (n * sz.lane.bytes) := ⟨rd.low,rd.normal⟩
  have sub := normal.sub _ _ fit
  have view : Versions.wordView V b (n * sz.lane.bytes) d := rd.bytes
  simp [skipParts]
  exact ⟨view.lane _ _ fit,sub.normal,sub.low⟩

theorem writes (sz : StructureSize) (n : Nat)
    (wr : CallSafety.Access.WriteGrant E s b (n * sz.lane.bytes)) :
    grantsFor (WriteGrant E s) b sz n 0 := by
  intro j hj
  have fit := Nat.mul_le_mul_right sz.lane.bytes hj
  rw [Nat.succ_mul] at fit
  simp [skipParts]
  exact (wr.sub _ _ fit).writeNormalOK

theorem loadView (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize)
    (ps : List Part) (d : Nat → BitVec (sz.lane.bytes * 8)) :
    (loadResult x rn post sz ps d).core.V = x.core.V := by
  rw [loadResult,indexView,loadedParts_core]

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
