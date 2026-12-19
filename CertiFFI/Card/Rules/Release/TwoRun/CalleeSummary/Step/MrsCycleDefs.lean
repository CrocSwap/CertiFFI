/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Std IsaWitness.Forms.System.Missing11
set_option autoImplicit false

/-- The fields of `mrs Xt, tpidr_el0` (`op0 = 3`, `op1 = 3`, `CRn = 13`, `CRm = 0`, `op2 = 2`). -/
def tpidrFields (rt : BitVec 5) : Mrs.Fields := ⟨1#1, 3#3, 13#4, 0#4, 2#3, rt⟩

/-- The locations `mrs Xt, tpidr_el0` reads beyond the user view. -/
def mrsLocs : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2, .bBitVec_64 .TPIDR_EL0]

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
