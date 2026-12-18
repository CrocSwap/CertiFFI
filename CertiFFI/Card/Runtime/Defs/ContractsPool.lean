/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Contracts
/-!
# Allocator contract with a pool bound (row V, reviewer-2 MED-1 (b) condition 2; boss: b2 for v2)

`AllocSmallIn M sz K Pool`: `AllocSmall M sz K` whose post also states that every byte of the new
block lies in `Pool`. A NEW interface version beside
`AllocSmall` (definitions only); `AllocSmall` is unchanged. A caller that keeps the pool writable
throughout its write window needs this to know its stores into the fresh block are
covered. Showing the v2 allocator meets it is the callee-contract owner's.
-/
@[expose] public section
namespace CertiFFI.Card.Runtime
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call
set_option autoImplicit false

/-- `AllocSmall` with the new block inside `Pool`. -/
def AllocSmallIn (M : HeapModel) (sz K : Nat) (Pool : VA → Prop) : CallContractW Heap where
  pre := (AllocSmall M sz K).pre
  post v h v' h' := (AllocSmall M sz K).post v h v' h' ∧
    ∀ va, InBlock (v'.gpr 0, sz) va → Pool va
  writes := (AllocSmall M sz K).writes
  stack := K

end CertiFFI.Card.Runtime
end
