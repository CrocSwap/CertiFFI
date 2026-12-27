/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Execution.Assumptions.Premises

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- C1: the pure chip-conformance (b) fields of `CardEntryS` at view state `s`. -/
structure ChipConfAt (s : State) : Prop where
  chip : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset s)
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  /-- FEAT_NV2, FEAT_GCS, FEAT_PMUv3_ICNTR not implemented (Doug D2404 (a)). -/
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
