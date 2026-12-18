/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.Entry

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.CT
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false

/-- Bytewise public placement for just the descriptors selected by one specification walk.
Covers the update address even when the translation faults after reaching the leaf. -/
def Placed (l : Layout) (s : State) (va : BitVec 64) (c : Cfg) : Prop :=
  ∀ reads res, c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = (reads, res) →
    ∀ p ∈ reads, ∀ j : Fin 8, PublicByte l (p + j.val) ∧ BackedRam s (p + j.val)

/-- Every actual transfer in this cut stays within public backed RAM. -/
def PublicWalk (l : Layout) (s : State) (es : List Event) : Prop :=
  ∀ wr p n, (wr, p, n) ∈ memAccesses es → n = 8 ∧
    ∀ j < n, PublicByte l (p + j) ∧ BackedRam s (p + j)

end CertiFFI.Card.Rules.Release.CT
