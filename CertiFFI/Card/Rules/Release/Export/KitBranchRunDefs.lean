/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.KitBranch
open IsaWitness.Std

set_option autoImplicit false

/-- Every profiling call from a `K` state returns, to a `K` state. -/
def ProfKeeps (K : State → Prop) : Prop :=
  ∀ (st : State) (op : ProfOp), K st → ∃ t, (Call.profile op).run st = .ok () t ∧ K t

end CertiFFI.Card.Rules.Release.Export.KitBranch
