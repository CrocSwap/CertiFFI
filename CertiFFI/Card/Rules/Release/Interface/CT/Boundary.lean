/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.V1

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
namespace CertiFFI.Card.Rules.Release.CT
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Reset the decoder retry latch only between successive top-level calls.
The terminal state is the raw result of the last call. -/
def boundary (t : State) : List Tick → State
  | [] => t
  | _ :: _ => { t with regs := Register.SEE.set (-1) t.regs }

variable (real : Type) [SailReal real]

/-- Each tick still records a raw Sail call. The D306 reset produces no tick. -/
def BoundaryRun (l : Layout) (t : State) : Nat → State → List Tick → Prop
  | i, s, [] => i = l.loads + 1 ∧ s = t ∧ s.regs._PC = (target l)
  | i, s, a :: rest =>
    ∃ u, Normal real l i s u a ∧ BoundaryRun l t (i + 1) (boundary u rest) rest

/-- Ordered model pilot with the cycle boundary made explicit. -/
structure Boundary (inv : InventoryWitnesses) (l : Layout) (profile : State → Prop) : Prop where
  binding : Bound inv l
  exercise : Exercised l profile
  paired : ∀ s t, Admitted l profile s → Admitted l profile t → Related l s t →
    ∃ xs u v, BoundaryRun real l u 0 s xs ∧ BoundaryRun real l v 0 t xs ∧ Final l u v

end CertiFFI.Card.Rules.Release.CT
