/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate

set_option autoImplicit false

/-- The plan of an EL0-writable range: entry `i` is the byte's EL0 write translation. -/
def wPlan (s : State) (va : BitVec 64) (n : Nat) : List (Nat × Option LeafUpdate) :=
  (List.range n).map fun i => (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)

section
end
end CertiFFI.Card.Rules.Release.Export.WriteReadyView
