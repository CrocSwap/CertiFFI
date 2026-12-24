/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopePlan

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
open CertiFFI.Card.Walk
open CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CT0Route Standalone
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The envelope and ordinary functions use one loaded image, independently
of the invocation's return sentinel. Both the code and the operand row come
from the same listing and the same in-range instruction. -/
theorem placed {c : Context} {t : Listing.Text}
    (hc : c.base = Shared.base) (mem : t ∈ EnvelopePlan.texts) (a : CtSignArgs)
    (rows : rowsOK t (Indexed.width t) = true) :
    Placed (EnvelopePlan.access c) (imageEnv witnessLayout a witnessImage)
      (Shared.base t) t (Indexed.width t) := by
  have atWord (i : Nat) (hi : i < t.count) := EnvelopePlan.atWord (u := c) hc rfl mem i hi a
  have addr (i : Nat) (hi : i < t.count) : c.pc t i = pc (Shared.base t) t i := by
    rw [Context.pc, ite_eq_right (Nat.ne_of_lt hi), hc] <;> rfl
  have row (i : Nat) (hi : i ∈ List.range t.count) :
      t.check i = true ∧ 0 < Indexed.width t i := by
    unfold rowsOK at rows
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp rows i hi
  constructor
  · intro i hi
    rw [← addr i hi]
    exact (atWord i hi).1
  · intro i hi
    rw [← addr i hi]
    exact (atWord i hi).2
  · exact fun i hi => (row i (List.mem_range.mpr hi)).2
  · exact fun _ hi => Listing.Text.valid (List.all_eq_true.mpr fun j hj => (row j hj).1) hi

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
end
