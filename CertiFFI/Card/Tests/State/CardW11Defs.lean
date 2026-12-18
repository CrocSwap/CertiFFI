/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data

@[expose] public noncomputable section

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CardW11

/-- The ADD-immediate fields of `0x91000000`. -/
def addX : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 0#5, 0#5, 0#12, 0#1⟩

end CertiFFI.Card.Rules.Release.Export.CardW11
end
