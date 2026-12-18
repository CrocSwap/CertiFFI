/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

open IsaWitness.Std
namespace CertiFFI.Card.Rules.Release.Export.D2049.Loop
set_option autoImplicit false

/-- The PC counted down by one. -/
def dec (s : State) : State := { s with regs := { s.regs with _PC := s.regs._PC - 1 } }

/-- One step: the PC counts down by one. -/
def stepD (s t : State) : Prop := t = dec s

/-- The start: the default state at PC 4. -/
def s0 : State := { (default : State) with regs := { (default : State).regs with _PC := 4 } }

def InvD (i : Nat) (s : State) : Prop := s.regs._PC = BitVec.ofNat 64 (4 - 2 * i)
def varD (s : State) : Nat := s.regs._PC.toNat / 2
def FrameD (s t : State) : Prop := t.mem = s.mem
def QD (s : State) : Prop := s.mem = s0.mem

end CertiFFI.Card.Rules.Release.Export.D2049.Loop
