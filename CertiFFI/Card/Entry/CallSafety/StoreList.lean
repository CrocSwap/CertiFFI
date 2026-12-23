/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Versions

/-! Byte array results. The caller supplies a list equation. The store loop
supplies every byte and the frame, including when there are no stores. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

def byteAt (xs : List (BitVec 8)) (i : Nat) := xs[i]?.getD 0

def ByteOutput (V U : Bytes) (dst : BitVec 64) (n : Nat) (ys : List (BitVec 8)) : Prop :=
  ys.length = n ∧ View U dst n (byteAt ys) ∧ Effect V U dst n

variable {V U : Bytes} {dst : BitVec 64} {n : Nat} {b : BitVec 8}
  {xs ys : List (BitVec 8)}

theorem ByteOutput.fill (view : View U dst n (fun _ => b)) (frame : Effect V U dst n)
    (eq : List.replicate n b = ys) : ByteOutput V U dst n ys := by
  subst ys
  refine ⟨List.length_replicate, view.map_eq ?_, frame⟩
  intro i hi
  simp [byteAt, hi]

theorem ByteOutput.copy (view : View U dst xs.length (byteAt xs))
    (frame : Effect V U dst xs.length) (eq : xs = ys) : ByteOutput V U dst xs.length ys := by
  subst ys
  exact ⟨rfl, view, frame⟩

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
