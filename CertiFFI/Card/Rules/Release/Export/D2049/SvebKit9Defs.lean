/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit9Defs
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

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9
