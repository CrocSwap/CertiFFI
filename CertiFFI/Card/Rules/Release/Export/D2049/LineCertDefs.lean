/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

open IsaWitness.Std

namespace CertiFFI.Card.Rules.Release.Export.D2049.LineCert
set_option autoImplicit false

/-- `s0` with PC `p`. -/
def at' (s0 : State) (p : BitVec 64) : State := { s0 with regs := { s0.regs with _PC := p } }

/-- One step: PC + 4. -/
def stepPC (s t : State) : Prop := t.regs._PC = s.regs._PC + 4

/-- The toy line's invariant: at index `k` the PC is `4k` (reviewer-2 MED: no literal `True`). -/
def invL : Nat → State → Prop := fun k s => s.regs._PC = BitVec.ofNat 64 (4 * k)

/-- The toy line's exit: the PC is the return address `8`. -/
def finL : State → Prop := fun t => t.regs._PC = 8

/-- The toy line's oracle: the PC is 4-aligned. -/
def qL : State → Prop := fun s => s.regs._PC.toNat % 4 = 0

end CertiFFI.Card.Rules.Release.Export.D2049.LineCert
