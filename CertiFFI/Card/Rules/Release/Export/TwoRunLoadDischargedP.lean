/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPair
public import IsaWitness.Release.Export.TwoRunLdpDischarged
import IsaWitness.Release.Export.FormsStepLoadStorePair
import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
import IsaWitness.Release.Export.TwoRunMemPolicy
public import CertiFFI.Card.Rules.Release.TwoRun.LoadWitness
public import IsaWitness.ModelIface.Step.Export.UserMappedLoad

/-! Concrete aligned single and paired read domains for guarded access descriptors. -/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunLoadDischargedP
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false

export IsaWitness.Release.TwoRun (AccRegsOk AlignedInScopeAtP PairAlignedInScopeAtP
  memRead_spairAtE_dischargedP memRead_two_spairAtE_dischargedP memReadP_spairAtE_dischargedP)

export IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
  (accRegsOk_start alignedInScopeAtP_nonvacuous pairAlignedInScopeAtP_nonvacuous
   start16 pairAlignedInScopeAtP_nonvacuous16)

end CertiFFI.Card.Rules.Release.Export.TwoRunLoadDischargedP
