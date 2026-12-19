/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.TwoRun.Labels

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunWitness
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-- The witness policy for B: the configuration registers and B's read set. -/
@[expose] noncomputable def witnessPubB : List Loc := readyLocs ++ Forms.Branch.B.data.reads

end CertiFFI.Card.Rules.Release.Export.TwoRunWitness
