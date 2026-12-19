/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe

/-!
# IsaWitness.Release.Export.LtbFaultVheTge

D2376 V2f-2b-2 (reviewer-2, D2157), split from `LtbFaultVhe` for the per-module time limit:
`HCR_EL2.TGE` and `HCR_EL2.E2H` are set at `stF` (VHE, as on GB10), so with `LtbFaultVhe.el2Enabled`
the routed level of its stage-1 fetch abort is EL2.

The witness uses the base VHE host flags. Additional runtime feature bits do not
participate in this routing calculation. Actual VHE deployment requires current boot evidence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness (stF)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVheTge
open IsaWitness.Release IsaWitness.Release.Export

/-- `HCR_EL2.TGE` and `HCR_EL2.E2H` are set at `stF` (VHE, the GB10 configuration). -/
theorem tge_e2h : (Register.HCR_EL2.get stF.regs).getLsbD 27 = true ∧
    (Register.HCR_EL2.get stF.regs).getLsbD 34 = true := by decide +kernel

/-- So the routed level of a stage-1 fetch abort taken from `stF`'s configuration is EL2. -/
theorem abortTarget_el2 : IsaWitness.Std.Exception.abortTarget
    (IsaWitness.Std.Regime.el2Enabled stF).1 ((Register.HCR_EL2.get stF.regs).getLsbD 27)
      false = 2#2 := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe.el2Enabled, tge_e2h.1]; rfl

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVheTge
