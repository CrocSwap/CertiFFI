/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.LoopDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

open IsaWitness.Std
open CertiFFI.Card.Rules.Release.Export.D2049.Loop
namespace CertiFFI.Card.Rules.Release.Export.D2049.LoopNd
set_option autoImplicit false

/-- The countdown that also increments `x1`. -/
def decX (s : State) : State :=
  { s with regs := { s.regs with _PC := s.regs._PC - 1,
                                 gpr := s.regs.gpr.set 1 (s.regs.gpr[1] + 1) } }

/-- One step: the PC counts down by one; `x1` is kept or incremented. -/
def stepN (s t : State) : Prop := t = dec s ∨ t = decX s

end CertiFFI.Card.Rules.Release.Export.D2049.LoopNd
