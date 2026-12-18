/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Step.Interface.Ready

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.S3RebuildStart

open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-- The run-state premises at a cycle start other than the fetch and word fields. -/
structure EntryRun (u : State) : Prop where
  el0 : u.regs.PSTATE.EL = 0#2
  aarch64 : u.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get u.regs < 0
  noTx : featureAt u.regs .FEAT_TME = false ∨ u.regs.TSTATE.depth = 0
  hnoReset : BttNotReset u.regs
  hnoIllegal : u.regs.PSTATE.IL = 0#1

end CertiFFI.Card.Rules.Release.Export.S3RebuildStart
