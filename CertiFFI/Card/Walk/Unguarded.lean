/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkUnguarded
public import CertiFFI.Card.Walk.Memory
public import IsaWitness.Release.Export.BranchOk
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
/-!
# Pages stay not guarded during a run

A cycle changes only the access and dirty flags of a page descriptor, so a page that is not guarded
at entry is not guarded later. A program that jumps through a register uses this at its target.
-/
open IsaWitness.Release.Export.Walk (unguarded_of_taken)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

theorem Walks.unguarded {s t : State} (p : Walks s t) {q : BitVec 64}
    (h : el0FetchGuarded? s q = some false) : el0FetchGuarded? t q = some false := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact unguarded_of_taken e.1 e.2 ih

end CertiFFI.Card.Walk
end
