/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.CardW11Defs
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data

@[expose] public noncomputable section

open CertiFFI.Card.Rules.Release.Export.CardW11

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9

set_option autoImplicit false
set_option linter.unusedVariables false

open ArmFull ArmFull.Functions

noncomputable abbrev addWr := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX
/-- The ADD's write as a GPR function: `X0 := AddWithCarry X0 0 0`. -/
noncomputable abbrev addF (g : Vector (BitVec 64) 31) : BitVec 64 :=
  (AddWithCarry g[0] (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false
    (IsaWitness.Forms.Impl.Forms.AddSubImm.immOf 0#12 0#1))
    (IsaWitness.Forms.Impl.Forms.AddSubImm.cin false)).1

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9
