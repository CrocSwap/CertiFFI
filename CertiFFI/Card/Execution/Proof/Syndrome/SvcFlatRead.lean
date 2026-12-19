/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `SvcFlatRead` — memory/flat-word preservation across SVC -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

namespace CertiFFI.Card.Execution.Proof.Syndrome
set_option autoImplicit false

/-- If two states have identical `mem`, their `memOf` functions agree everywhere. -/
theorem memOf_eq_of_mem {s t : State} (hm : t.mem = s.mem) : memOf t = memOf s := by
  unfold memOf; rw [hm]

/-- If two states agree on `mem` and `cfgAt`, then `ReadableLeaf` is preserved (`SvcFlatRead`). -/
theorem readableLeaf_of_mem_cfg {s t : State} {va : BitVec 64}
    (hm : t.mem = s.mem) (hcfg : ∀ c, cfgAt t va = some c → cfgAt s va = some c)
    (hr : ReadableLeaf s va) : ReadableLeaf t va := by
  intro c hc
  rw [memOf_eq_of_mem hm]
  exact hr c (hcfg c hc)

/-- Flat word congruence under pointwise agreement of the flat byte image on `[v, v + 3]`. -/
theorem flatWordAt_congr {f g : BitVec 64 → BitVec 8} {v : BitVec 64}
    (h0 : f v = g v) (h1 : f (v + 1) = g (v + 1))
    (h2 : f (v + 2) = g (v + 2)) (h3 : f (v + 3) = g (v + 3)) :
    flatWordAt f v = flatWordAt g v := by
  unfold flatWordAt
  rw [h0, h1, h2, h3]

end CertiFFI.Card.Execution.Proof.Syndrome
