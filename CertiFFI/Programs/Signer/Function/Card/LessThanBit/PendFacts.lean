/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Rules.Release.Export.CT0LdpHcall
public import IsaWitness.Release.Export.Assumptions.Routes
public import OSWitness.Deploy.ArrivalView
import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF

/-!
# State facts across an arriving interrupt

An environment chain keeps every register except the model's pending interrupt (`SamePend`). The
pending interrupt is not a translation control and no premise reads it. So the program's view, the
memory backing, the chip premises and the kernel-maintained premises carry over.
-/
open IsaWitness.Release.Export.S3RebuildCfg (noAlignCheck_of_agree rebuildLocs)
open IsaWitness.Release.Export.SvebEnvRebuild (kept_of_pend)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUser (census_of_agree)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.PendFacts
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.ModelIface.Model
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CT0AluCard
open IsaWitness.Release.Export.SvebEnvRebuild (kept_of_pend)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
set_option autoImplicit false

variable {s t : State}

/-- The pending interrupt is not a translation control. Memory may differ. -/
theorem cfgAt_of_pend (h : SamePend s.regs t.regs) (va : BitVec 64) : cfgAt t va = cfgAt s va :=
  CT0WF.cfgAtControlLocal s t va (h.agree (by decide +kernel))

theorem viewKeep_of_pend (h : SamePend s.regs t.regs) (mem : t.mem = s.mem) : ViewKeep s t :=
  ViewKeep.ofInt (CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.viewKeep_of_cfg_mem
    (cfgAt_of_pend h) mem)

theorem dataBacked_of_pend [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    (h : SamePend s.regs t.regs) (mem : t.mem = s.mem)
    (be : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (ram : DataMemoryBacked s) :
    DataMemoryBacked t := by
  have cfg := cfgAt_of_pend h
  obtain ⟨x, regs⟩ := h
  exact IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem cfg mem
    (IsaWitness.Release.TwoRun.DataBackedFrame.littleEndian_of_eqs be
      (by rw [regs]; exact be) (by rw [regs]; rfl) (by rw [regs]; rfl) (by rw [regs]; rfl)
      (by rw [regs]; rfl) (by rw [regs]; rfl) ram.littleEndian) ram

/-- The program sees the same registers, memory and mappings. -/
theorem userSide_of_pend (h : SamePend s.regs t.regs) (mem : t.mem = s.mem) :
    userSide t = userSide s := by
  have cfg := cfgAt_of_pend h
  have pm : memOf t = memOf s := by unfold memOf; rw [mem]
  have regs : OSWitness.Machine.userRegs t = OSWitness.Machine.userRegs s := by
    obtain ⟨x, e⟩ := h
    have ht : t = { t with regs := Register.__GIC_Pending.set x s.regs } := by
      cases t; cases e; rfl
    rw [ht]
    rfl
  have map : userMap t = userMap s := by
    funext va
    simp only [userMap, readTranslation, fetchTranslation,
      IsaWitness.Std.UserTranslation.readTranslation,
      IsaWitness.Std.UserTranslation.fetchTranslation, el0ReadPA?, el0Write?, el0FetchPA?, cfg, pm]
  have bytes : userMem t = userMem s := by
    funext va
    simp only [userMem, el0ReadByte?, cfg, pm, mem]
  unfold OSWitness.Contract.userSide
  rw [regs, map, bytes]

theorem chip_of_pend (h : SamePend s.regs t.regs) (chip : ChipPremises s) : ChipPremises t := by
  have census : CensusReady t.regs := census_of_agree (h.agree (by decide +kernel)) chip.census
  obtain ⟨x, regs⟩ := h
  let m : State := { t with regs := s.regs }
  have cm : ChipPremises m :=
    IsaWitness.Release.Export.Proof.Translation.chipPremises_of_regs_eq chip rfl
  have ht : t = { m with regs := Register.__GIC_Pending.set x s.regs } := by
    cases t; cases regs; rfl
  rw [ht] at census ⊢
  exact ⟨cm.aa64el0, cm.noAArch32Above, cm.implementationParameters, cm.securityEncoding, census,
    cm.intCfg, cm.nonSecure, cm.gcsEnRes0, cm.ls64Dep, cm.noMteStoreOnly, cm.mte4PAuth2,
    cm.el3SysTrapRes0⟩

/-- The kernel-maintained premises at a state with its own memory backing. -/
theorem os_of_pend (h : SamePend s.regs t.regs) (os : OsMaintainedPremises s)
    (kept : CycleReadyKept s) (ns : NonSecureCycle s.regs) (ram : DataMemoryBacked t) :
    OsMaintainedPremises t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have k := kept_of_pend h ns kept
  have agree : Agree rebuildLocs s.regs t.regs := h.agree (by decide +kernel)
  have align := noAlignCheck_of_agree agree kept.ready.el0 kept.ready.noAArch32Above
    ⟨0, os.dataBacked.cfg 0⟩ os.memCfg.noAlignCheck
  obtain ⟨x, regs⟩ := h
  refine ⟨k.ready.cfg.software, k.ready.cfg.debugOff, k.ready.cfg.catchQuiet,
    k.ready.cfg.cycleReady, ?_, ⟨?_, ?_, align⟩, ?_, ?_, ram⟩
  · rw [regs]; exact os.syncCfg
  · rw [regs]; exact os.memCfg.lse2
  · rw [regs]; exact os.memCfg.noMTE2
  · unfold PerfUserAccessOff; rw [regs]; exact os.pmuUserOff
  · rw [regs]; exact os.noStep

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.PendFacts
