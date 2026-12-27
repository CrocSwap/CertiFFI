/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Base.Interface.FormSchema

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open Sail ArmFull

open IsaWitness.Std

open IsaWitness.Release.Export.CycleKeepsUserSplitPL

set_option autoImplicit false

/-- The per-form check at the W11 word: the declared writes avoid `avoidLocs` except
`PSTATE.EL`, and the calls are `branchTargetException` only. -/
def okForm {f : Form} (W : FormWitness f) : Bool :=
  (W.effects.writes.all fun x => avoidLocs.all fun l => l == .pstate .EL || !x.overlaps l) &&
    W.effects.calls.all fun k => decide (k = .branchTargetException)

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
