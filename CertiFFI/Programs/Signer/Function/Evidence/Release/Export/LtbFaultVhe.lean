/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
public import CertiFFI.Card.Rules.Release.Export.SvcCycle
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

/-!
# IsaWitness.Release.Export.LtbFaultVhe

D2376 V2f-2b-2 (reviewer-2, D2157): `LtbFaultWitness.stF` exercises the VHE branch. The EL0 regime
is EL2&0, `HCR_EL2.TGE` and `HCR_EL2.E2H` are set, EL2 is enabled, and so the routed level of
its stage-1 fetch abort is EL2.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness (stF)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier


/-- The EL0 translation regime at `stF` is EL2&0 (`CardFetchAbortExit`'s views antecedent):
`stF`'s configuration at its PC is `stC`'s, whose regime is EL2&0. -/
theorem regime : runVal (TranslationRegime EL0) stF = some .Regime_EL20 := by
  obtain ⟨c, acc, -, hIn, -⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness.fault0
  have hF : cfgAt stF (0x1000#64) = some c := hIn.cfg
  have e : cfgAt stF (0x1000#64) = cfgAt stC (0x1000#64) :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness.cfgAt_stF (0x1000#64)
  have hC : cfgAt stC (0x1000#64) = some c := e.symm.trans hF
  have r : runVal (TranslationRegime EL0) stF = runVal (TranslationRegime EL0) stC :=
    CertiFFI.Card.Rules.Release.Export.SvcCycle.regime_of_cfgEq (s := stC) (s' := stF) hC e
  exact r.trans CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.regime

/-- EL2 is enabled at `stF`. -/
theorem el2Enabled : (IsaWitness.Std.Regime.el2Enabled stF).1 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe
