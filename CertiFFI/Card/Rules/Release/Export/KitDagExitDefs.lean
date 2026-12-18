/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std
set_option autoImplicit false

/-- `t` is at the exit PC `p` with the predicate the card gives that exit. -/
def ExitAt (exits : List (BitVec 64 × (State → Prop))) (p : BitVec 64) (t : State) : Prop :=
  ∃ e ∈ exits, e.1 = p ∧ e.2 t

end CertiFFI.Card.Rules.Release.Export.SvebM1b
