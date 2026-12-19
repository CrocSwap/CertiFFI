/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-- The plan of an EL0-readable range: entry `i` is the byte's `readAt?`. -/
def viewPlan (s : State) (va : BitVec 64) (n : Nat) : List (Nat × Option LeafUpdate) :=
  (List.range n).map fun i => (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)

end CertiFFI.Card.Rules.Release.Export.ReadReadyView
