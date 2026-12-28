/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.GicPendingMono
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun
import IsaWitness.ModelIface.Summary.Export.GicPendingMono

/-!
# [X] `Release.Export.GicPendingMono`: `__GIC_Pending` monotonicity across `InstrCycle` (O16)

Exports:
- `topLevel_gicPendingMono`: any `.ok () t` run of `__TopLevel ()` satisfies
  `__GIC_Pending t ∈ {none, __GIC_Pending s}`.
- `instrCycle_gicPendingMono`: any `InstrCycle real inv s t` satisfies
  `__GIC_Pending t ∈ {none, __GIC_Pending s}` (zero `[StepFacts]`, zero `FLaws`, `std3`).
- `instrRun_gicPendingMono`: multi-cycle (`InstrRun real inv n s t`) induction.
-/

open IsaWitness.Release.Export.GicPendingMono (instrCycle_gicPendingMono)
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.InstrRun
namespace CertiFFI.Card.Rules.Release.Export.GicPendingMono
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem instrRun_gicPendingMono {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {n : Nat} {s t : State} (h : InstrRun real inv n s t) :
    Register.__GIC_Pending.get t.regs = none ∨
    Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs := by
  induction h with
  | zero => exact Or.inr rfl
  | step hc _ ih =>
    rcases ih with ih | ih
    · exact Or.inl ih
    · rw [ih]; exact instrCycle_gicPendingMono hc

end CertiFFI.Card.Rules.Release.Export.GicPendingMono
