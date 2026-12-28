/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkCensusDefs
public import IsaWitness.ModelIface.Core.Interface.Model

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The rest of the walk baseline apart from `EDSCR`: in the OK-path write set of a memory read
(`memReadOkWrites15`: a GIC CPU-interface access, SPE sampling), so a load's footprint does not
keep them; a separate piece (GIC monotonicity, SPE off). -/
@[expose] def walkGicSpe : List Loc :=
  [.bBitVec_32 .GICC_CTLR, .bVector_Bool_32 .SPESampleCounterPending,
   .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active,
   .bOption_InterruptID .__GIC_Pending]

end CertiFFI.Card.Rules.Release.TwoRun
