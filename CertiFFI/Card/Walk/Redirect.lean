/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Region

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std

def redirectAt (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) : State :=
  { s with regs := { s.regs with _PC := pc, gpr := g, SP_EL0 := sp } }

def redirect (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) : State :=
  { s with regs := { s.regs with _PC := pc, gpr := g } }

end CertiFFI.Card.Walk
end
