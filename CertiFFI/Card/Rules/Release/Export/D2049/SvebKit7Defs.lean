/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit7Defs
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Tests.State.CardW11Defs
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

open CertiFFI.Card.Rules.Release.Export.CardW11

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit7

set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std

open CertiFFI.Card.Tests.State.W11

/-- One straight-line step: the PC advances by 4. -/
abbrev bump (s t : State) : Prop := t.regs._PC = s.regs._PC + 4#64

/-- The two-instruction line's invariant at index `k`: the PC is `4 k` (reviewer-2 MED: a real
per-index invariant, carried by the preserve clause from index 0 to 1). -/
abbrev invB : Nat → State → Prop := fun k s => s.regs._PC = BitVec.ofNat 64 (4 * k)

/-- The line's exit: the PC is the return address `8`. -/
abbrev finB : State → Prop := fun t => t.regs._PC = 8#64

/-- The oracle: a 4-aligned PC, kept by every `bump` step. -/
abbrev qB : State → Prop := fun s => s.regs._PC.toNat % 4 = 0

/-- `st` with its PC moved to `0` (it already is `0`; stated by update for `rfl`). -/
abbrev s0 : State := { st with regs := { st.regs with _PC := 0#64 } }

abbrev addW := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX
abbrev addF := IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit7
