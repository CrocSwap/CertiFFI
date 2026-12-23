/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Step.Export.InterruptView
/-!
# When an instruction may be the target of an indirect branch

An indirect branch leaves `PSTATE.BTYPE` nonzero, and the next instruction then faults only if its
page is guarded (`PROT_BTI`). So a function can be entered through a pointer or a PLT stub when its
first instruction is on a page that is not guarded.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace CertiFFI.Card.Walk
set_option autoImplicit false

/-- The instruction at the current PC takes no branch-target fault: `BTYPE` is zero, or its page
is not guarded. `none` (the view makes no claim about the page) does not count as not guarded. -/
def BranchOk (s : State) : Prop :=
  s.regs.PSTATE.BTYPE = 0#2 ∨ el0FetchGuarded? s s.regs._PC = some false

/-- The decoder's `SEE` reset changes neither `BTYPE` nor the page. -/
theorem BranchOk.reset [IsaWitness.ModelIface.Step.StepFacts] {s : State} (h : BranchOk s) :
    BranchOk (seeReset s) := by
  refine h.imp id fun g => ?_
  have e : el0FetchGuarded? (seeReset s) s.regs._PC = el0FetchGuarded? s s.regs._PC := by
    unfold el0FetchGuarded?
    rw [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
    rfl
  exact e.trans g

/-! `BTYPE = 0` is accepted wherever `BranchOk` is asked for, also after the `SEE` reset. -/
instance (s : State) : Coe (s.regs.PSTATE.BTYPE = 0#2) (BranchOk s) := ⟨Or.inl⟩
instance (s : State) : Coe (s.regs.PSTATE.BTYPE = 0#2) (BranchOk (seeReset s)) := ⟨Or.inl⟩
instance [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    Coe (BranchOk s) (BranchOk (seeReset s)) := ⟨BranchOk.reset⟩

end CertiFFI.Card.Walk
