/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.LogicalShift.Data

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit4
set_option autoImplicit false

/-- `ORR X0, X1, X2`. -/
def orr : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands := ⟨1#1, 0#5, 1#5, 2#5, 0#2, 0#6⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit4
