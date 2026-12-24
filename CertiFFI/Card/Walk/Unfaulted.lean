/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.BranchOk
public import IsaWitness.Base.Interface.EndOfDecode

/-! The branch-target check at the decoder input. -/
@[expose] public section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The decoder raises no branch-target exception from these registers. -/
def Unfaulted (r : Regs) : Prop := ∀ s : State, s.regs = r → btiFault s = false

theorem Unfaulted.clear {r : Regs} (h : r.PSTATE.BTYPE = 0#2) : Unfaulted r := by
  rintro s rfl
  simp [btiFault,h]

theorem Unfaulted.unguarded {r : Regs} (h : ArmFull.Register.InGuardedPage.get r = false) :
    Unfaulted r := by
  rintro s rfl
  simp only [btiFault,h,Bool.false_and]

/-- The check does not read `SEE`. -/
theorem Unfaulted.see {r : Regs} (h : Unfaulted r) (i : Int) :
    Unfaulted (ArmFull.Register.SEE.set i r) := by
  intro s eq
  have same : btiFault s = btiFault {s with regs := r} := by
    unfold btiFault
    rw [eq]
    rfl
  rw [same]
  exact h _ rfl

end CertiFFI.Card.Walk
