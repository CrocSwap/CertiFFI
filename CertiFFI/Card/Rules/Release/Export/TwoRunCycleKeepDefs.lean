/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
open IsaWitness.Std IsaWitness.Std.Cycle.InstrFrame
set_option autoImplicit false

/-- The cycle's bookkeeping footprint before the end phase: prefix, fetch and `userMid`. -/
def cycleFp : List Loc := prefixFp ++ fetchFp ++ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp

end CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
