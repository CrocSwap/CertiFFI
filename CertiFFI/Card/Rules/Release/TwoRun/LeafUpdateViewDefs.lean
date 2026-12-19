/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The state after `alt`'s leaf update. -/
abbrev upd (s : State) (c : Cfg) (alt : Alt) : State :=
  { s with mem := applyUpdate c.ee s.mem alt.update }

end CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
