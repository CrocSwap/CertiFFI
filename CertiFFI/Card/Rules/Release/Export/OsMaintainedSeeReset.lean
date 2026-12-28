/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunOsMaintainedSeeReset
public import CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunSeeReset
public import IsaWitness.Cycle.Interface.StateFacts
/-!
# OsMaintainedSeeReset: the OS-maintained premises survive `seeReset` (contract C5)

`seeReset s` sets only the internal `SEE` register. `osMaintained_seeReset`: the OS-maintained
premises at `s` (what OSWitness `DeploymentConstraints.maintains` gives at a resume state) hold at
`seeReset s`, the state a cycle starts from, given the EL0 AArch64 user context at `s`
(`bigEndPre`, `Debug.UserCtx`, `NonSecureCycle`). Register facts carry over by definition or by
`agree_seeReset` (`SEE` overlaps none of their locations); the debug answers are re-derived from the
registers (as `SvebEnvRebuild.kept_of_regs`); the walk facts by `cfgAt_seeReset` (memory is
unchanged); alignment and endianness by `noAlignCheck_of_agree` / `littleEndian_of_agree`.
Instances: the closed `SveV1Closed` ones.
-/
open IsaWitness.Release.Export.OsMaintainedSeeReset (agree_rebuild_seeReset)
open IsaWitness.Release.Export.S3RebuildCfg (noAlignCheck_of_agree)
open IsaWitness.Release.Export.CycleKeepsUser (agree_seeReset answers_unique kmc_of_agree)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.SveV1Closed
namespace CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
set_option autoImplicit false

section
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- **C5.** The OS-maintained premises at an EL0 AArch64 user state hold at its cycle start. -/
theorem osMaintained_seeReset {s : State} (h : OsMaintainedPremises s)
    (hbe : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (hU : Debug.UserCtx s)
    (hNS : NonSecureCycle s.regs) : OsMaintainedPremises (seeReset s) := by
  have hA := agree_rebuild_seeReset s
  have kmcB : KernelMaintainedCfg (seeReset s).regs :=
    kmc_of_agree (agree_seeReset (by decide +kernel) s) rfl h.software h.software.mair
  have hUB : Debug.UserCtx (seeReset s) := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hU
    exact ⟨u1, u2, u3, u4, u5, u6⟩
  have hNSB : NonSecureCycle (seeReset s).regs := hNS
  have hOff : Debug.Off (seeReset s) := by
    obtain ⟨wv, hw, hde, tda, st⟩ := h.debugOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers s)
    have eB : Exception.edscrB (seeReset s).regs = Exception.edscrB s.regs := rfl
    have e0 := answers_unique h.debugOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers s)
    have hecc := IsaWitness.Std.Debug.edeccr_answers (seeReset s)
    rw [show BitVec.slice (Register.OSECCR_EL1.get (seeReset s).regs) 0 32 = 0#32 from
      e0.symm] at hecc
    refine ⟨h.debugOff.mdscr, ⟨⟨Exception.edscrB (seeReset s).regs,
      IsaWitness.Std.Debug.edscr_answers (seeReset s), ?_, ?_, ?_⟩, hecc,
      h.debugOff.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUB hNSB kmcB,
      h.debugOff.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUB hNSB kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have hMem : Mem.Store.MemPremises (seeReset s) :=
    ⟨h.memCfg.lse2, h.memCfg.noMTE2,
      noAlignCheck_of_agree hA hbe.1 hbe.2.2.1 ⟨0, h.dataBacked.cfg 0⟩ h.memCfg.noAlignCheck⟩
  have hDB : Cycle.DataMemoryBacked (seeReset s) := by
    obtain ⟨hc, hw, hp, ht, hle⟩ := h.dataBacked
    refine ⟨fun va => by rw [IsaWitness.Release.TwoRun.cfgAt_seeReset]; exact hc va,
      fun va c hcfg => hw va c (by rwa [IsaWitness.Release.TwoRun.cfgAt_seeReset] at hcfg),
      fun va c hcfg => hp va c (by rwa [IsaWitness.Release.TwoRun.cfgAt_seeReset] at hcfg),
      fun va c hcfg a hf hwr alt halt pa at' nG gp hout va' c' hcfg' =>
        ht va c (by rwa [IsaWitness.Release.TwoRun.cfgAt_seeReset] at hcfg) a hf hwr alt halt pa
          at' nG gp hout va' c' (by rwa [IsaWitness.Release.TwoRun.cfgAt_seeReset] at hcfg'),
      IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hA hbe hbe hle⟩
  exact ⟨kmcB, hOff, h.catchQuiet, ⟨h.cycleReady.emulatorOff, h.cycleReady.edesrZero⟩,
    h.syncCfg, hMem, h.pmuUserOff, h.noStep, hDB⟩
end

end CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
