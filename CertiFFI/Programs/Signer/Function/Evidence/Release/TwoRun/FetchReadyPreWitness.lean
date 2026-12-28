/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.FetchReadyPre
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready

/-!
# `Release.TwoRun.FetchReadyPreWitness`: `fetchReady_pipeReg` / `fetchReady_fetchAddrSet` apply

Non-vacuity (D2049): at the CT0 witness entry state `stK k` (`LtbCt0Ready.fetchReady_stK`),
`FetchReady` holds after the cycle prefix's `pipeReg` write and the fetch address's
`fetchAddrSet`.
-/

open IsaWitness.Release.TwoRun.FetchPre (fetchReady_fetchAddrSet fetchReady_pipeReg)
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchPre
open IsaWitness.Release.TwoRun.FetchPre
open IsaWitness.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.Std CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrSet)
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem fetchPre_nonvacuous (k : Bool) (pubMem : Nat → Prop)
    (hp : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubMem pa) :
    IsaWitness.Release.TwoRun.FetchReady pubMem (setReg pipeReg () (stK k)) ∧
      IsaWitness.Release.TwoRun.FetchReady pubMem
        { setReg pipeReg () (stK k) with regs := fetchAddrSet (setReg pipeReg () (stK k)).regs } :=
  have h := fetchReady_pipeReg (fetchReady_stK k pubMem hp)
  ⟨h, fetchReady_fetchAddrSet h⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchPre
