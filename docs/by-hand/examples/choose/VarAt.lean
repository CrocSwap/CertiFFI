/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.CallJoint
/-! A global variable for a called function. `V` is the caller's snapshot before the BL; it can differ from the entry, for the caller may have written the variable. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false

/-- What the caller may use, the called function may use: `old` is the variable at the caller's entry, `x` what it holds in the snapshot before the BL. -/
theorem varAt {E : Env} {target pc next base : BitVec 64} {s v : State} {out : StateSnap} {fs : List Claim.Code} {g : Variable} {x0 x : Contents g.parts} (enter : Entry E target pc s out v)
    (old : VariableGiven base g E s x0) (there : ∀ j < g.size, (out.V (g.start base + BitVec.ofNat 64 j)).isSome)
    (fit : ∀ q ∈ g.parts, q.offset + q.size * q.count ≤ g.size) (holds : Claim.Memory.Holds out.V (g.start base) g.parts x) : VariableGiven base g (Claim.only E fs next) v x where
  some := old.some
  low := old.low
  read := ⟨grantAt enter old.read.1.toNormal there, holdsAt enter old.read.1.low g.parts x fit holds⟩
  write w := writeGrantAt enter (old.write w)
end CertiFFI.Card.Entry.CallSafety.PathCall
