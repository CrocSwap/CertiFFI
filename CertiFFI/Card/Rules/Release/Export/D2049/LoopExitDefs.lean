/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

open IsaWitness.Std

namespace CertiFFI.Card.Rules.Release.Export.D2049.LoopExit
set_option autoImplicit false

/-- One step: `x0 - 1` while `x0 ≠ 0`, else PC + 4. -/
def nxt (s : State) : State :=
  if s.regs.gpr[0] = 0 then { s with regs := { s.regs with _PC := s.regs._PC + 4 } }
  else { s with regs := { s.regs with gpr := s.regs.gpr.set 0 (s.regs.gpr[0] - 1) } }

def stepE (s t : State) : Prop := t = nxt s

/-- The start: PC `0x100`, `x0 = 4`. -/
def s1 : State :=
  { (default : State) with
    regs := { (default : State).regs with
      _PC := 0x100, gpr := (default : State).regs.gpr.set 0 4 } }

def InvL (i : Nat) (s : State) : Prop :=
  s.regs.gpr[0] = BitVec.ofNat 64 (4 - 2 * i) ∧ s.regs._PC = 0x100
def varE (s : State) : Nat := s.regs.gpr[0].toNat / 2
def FrameE (s t : State) : Prop := t.mem = s.mem
def QE (s : State) : Prop := s.mem = s1.mem
def InvX (_ : Nat) (s : State) : Prop := s.regs.gpr[0] = 0
def FinX (s : State) : Prop := s.regs.gpr[0] = 0

end CertiFFI.Card.Rules.Release.Export.D2049.LoopExit
