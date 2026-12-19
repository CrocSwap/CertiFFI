/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFacts
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFactsWitness
set_option autoImplicit false
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release.TwoRun CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regs_stK regsK)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

/-- The guarded-page bit that differs from `stK true`'s. -/
noncomputable def bK : Bool := !(Register.InGuardedPage.get regsK)

/-- `stK true` after the fetch's bookkeeping writes, `InGuardedPage` flipped. -/
noncomputable def tB : State :=
  { stK true with regs := fetchInstrRegs (stK true).regs (some bK) }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFactsWitness
