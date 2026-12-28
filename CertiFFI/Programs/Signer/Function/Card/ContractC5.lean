/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractC5

Contract phase C5 (resume keeps the OS-maintained configuration): at a resume state `s` of the
deployment (`D.maintains`'s premises), the OS-maintained cycle-start premises hold at the cycle
start `seeReset s`, given the EL0 AArch64 user context at `s`
(`OsMaintainedSeeReset.osMaintained_seeReset`). `sysCfgR_of_resume`: these supply every
OS-maintained field of `SysCfgR` / `SysCfgM` (`software`, `debugOff`, `catchQuiet`, `cycleReady`,
`syncCfg`, `pmuUserOff`, `noStep`; `memCfg`, `dataBacked`); the remaining fields (chip, host,
run and fetch facts, `ReadDescDisjoint`) are not fixed by the OS and stay hypotheses.
-/
open IsaWitness.Release.Export.Assumptions (ChipPremises)
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractC5
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Release OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate

/-- **C5.** At a deployment resume state with the EL0 user context, the OS-maintained premises
hold at the cycle start. Non-vacuity OPEN (W4): witnessed at W4's post-seal write resume; until
then not citable by any claims.tsv or premise row (reviewer-2). -/
theorem osMaintained_of_resume {O : OSContract} (D : DeploymentConstraints O) {s : State}
    {k : O.K} {tid : O.Tid} (hR : O.resumeInv s k tid) (hQ : D.observers.Quiet s)
    (hC : ∃ c ∈ D.placement.cpus, D.chip.onCore c s) (hE : ModelEmulatorOff s)
    (hbe : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (hU : Debug.UserCtx s)
    (hNS : UserView.NonSecureCycle s.regs) : OsMaintainedPremises (seeReset s) :=
  CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset.osMaintained_seeReset
    (D.maintains s k tid hR hQ hC hE) hbe hU hNS

/-- **C5, `SysCfgR` form.** The OS-maintained fields of `SysCfgR` / `SysCfgM` at a resume state
come from `osMaintained_of_resume`; the others are the remaining hypotheses. Non-vacuity OPEN
(W4): witnessed at W4's post-seal write resume; until then not citable (reviewer-2). -/
theorem sysCfg_of_resume {O : OSContract} (D : DeploymentConstraints O) {s : State}
    {k : O.K} {tid : O.Tid} (hR : O.resumeInv s k tid) (hQ : D.observers.Quiet s)
    (hC : ∃ c ∈ D.placement.cpus, D.chip.onCore c s) (hE : ModelEmulatorOff s)
    (hbe : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (hU : Debug.UserCtx s)
    (hNS : UserView.NonSecureCycle s.regs)
    (host : HostCfg (seeReset s)) (chip : ChipPremises (seeReset s))
    (run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s))
    (cfgScope : CfgScope (seeReset s)) (emu : ModelEmulatorOff (seeReset s))
    (user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (cfg0 : ∃ (c : Translate.Cfg) (acc : ArmFull.AccessDescriptor),
      ifetchAcc (seeReset s) = some acc ∧
      Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56)
    (btypeNext : ArmFull.Register.BTypeNext.get (seeReset s).regs = 0#2)
    (feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true)
    (featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
      featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (tlb : Register.__tlb_enabled.get s.regs = false) (a64 : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    SysCfgR s ∧ SysCfgM s := by
  have h := osMaintained_of_resume D hR hQ hC hE hbe hU hNS
  exact ⟨⟨host, chip, h.software, h.debugOff, h.catchQuiet, h.cycleReady, h.syncCfg,
    h.pmuUserOff, h.noStep, run, cfgScope, emu, user, cfg0, btypeNext, feat, featOff, tlb, a64⟩,
    ⟨rdd, h.memCfg, h.dataBacked⟩⟩

end CertiFFI.Programs.Signer.Function.Card.ContractC5
