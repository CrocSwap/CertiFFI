/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.Routes
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealLdp
public import CertiFFI.Card.Rules.Release.Export.S3EntryOfFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameNext
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
/-!
# The sealed card's first instruction: the post state's entry facts (D2504 S4)

`ldp0_post`: after the successful `ldp x8, x11, [x1, #8]` cycle `stS → t`
(`LtbSealLdp.ldp0_cycle`), `t` is again a card entry state in the sense of the card's
system-side entry facts: at `seeReset t` the walk-read separation, `NormalLeaf` on VAs below
`0x180`, every walk read backed (any access, any VA in scope), the host regime (`EL2&0`,
`HCR_EL2.TGE = 1`, `SCR_EL3.IRQ = 0`), the User entry premises (`S3EntryOfFrame.entry_of_frame`),
the fetch configuration at the new PC `0x84` (`S3RebuildFromFrame.hcfg`) and `BTypeNext = 0`;
at `t` the chip features (DIT, SSBS on; NV2, GCS, PMUv3_ICNTR off), the model TLB off and the A64
encoding latch. The memory facts move along the cycle's two `TakenInv` hops
(`SvebCycleTaken.cycle_taken`) with the configuration kept; the register facts along the rebuild
agreement (`next_agree`).
-/
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs rebuild_agree tc_sub)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealLdp
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2
open Sail ArmFull ArmFull.Functions

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- Walk reads stay backed along a `TakenInv` hop with the configuration kept. -/
private theorem readsBacked_taken {s e : State} (ti : TakenInv s e)
    (hc : ∀ x, cfgAt e x = cfgAt s x)
    (hb : ∀ (va : BitVec 64) (c : Cfg), cfgAt s va = some c → ∀ acc : Access,
      ∀ a ∈ (translate c (memOf s) acc va).reads, ∀ i < 8,
        (s.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false) :
    ∀ (va : BitVec 64) (c : Cfg), cfgAt e va = some c → ∀ acc : Access,
      ∀ a ∈ (translate c (memOf e) acc va).reads, ∀ i < 8,
        (e.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  intro va c hce acc a ha i hi
  have hcs : cfgAt s va = some c := (hc va).symm.trans hce
  rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken ti hcs acc] at ha
  exact ⟨S3V2Surge.takenInv_dom' ti _ (hb va c hcs acc a ha i hi).1,
    (hb va c hcs acc a ha i hi).2⟩

/-- **The post state of the sealed card's first instruction is a card entry state** (the
system-side facts). -/
theorem ldp0_post (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, InstrCycle real IsaWitness.Release.Export.FormInventory.fullInventory stS t ∧
      t.regs._PC = 0x84#64 ∧
      t.regs.gpr = (stS.regs.gpr.setIfInBounds 8 sealLR).setIfInBounds 11 0#64 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? stS q) ∧
      (∀ i, i < 0x180 → (el0ReadByte? t (BitVec.ofNat 64 i)).isSome ∧
        (el0FetchPA? t (BitVec.ofNat 64 i)).isSome) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) ∧
      (∀ i, i < 0x180 →
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) (BitVec.ofNat 64 i)) ∧
      (∀ (va : BitVec 64) (c : Cfg), cfgAt (seeReset t) va = some c → ∀ acc : Access,
        ∀ a ∈ (translate c (memOf (seeReset t)) acc va).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false) ∧
      runVal (TranslationRegime EL0) (seeReset t) = some .Regime_EL20 ∧
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (seeReset t).regs) = 1#1 ∧
      _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get (seeReset t).regs) = 0#1 ∧
      ChipPremises (seeReset t) ∧ OsMaintainedPremises (seeReset t) ∧
      IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset t) ∧ CfgScope (seeReset t) ∧
      ModelEmulatorOff (seeReset t) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset t) ∧
      (∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset t) = some acc ∧
        InScope (seeReset t) (seeReset t).regs._PC acc c ∧ c.oaBits < 56) ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      (featureAt t.regs .FEAT_DIT = true ∧ featureAt t.regs .FEAT_SSBS = true) ∧
      (featureAt t.regs .FEAT_NV2 = false ∧ featureAt t.regs .FEAT_GCS = false ∧
        featureAt t.regs .FEAT_PMUv3_ICNTR = false) ∧
      Register.__tlb_enabled.get t.regs = false ∧
      t.regs.«__ThisInstrEnc» = .__A64 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨t, ⟨c, acc, sF, B⟩, hcyc, hc, hpc, hg, hview, hcfgT, hres⟩ := ldp0_cycle real
  have hst := seeReset_stS
  have hav := hav0
  obtain ⟨sX, ti1, c1, ti2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav hcyc
  rw [hst] at ti1 c1 c2
  have c2' : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va => (c2 va).trans (c1 va).symm
  have hag := next_agree B hav hcyc
  rw [hst] at hag
  have hraw : Agree rebuildLocs (seeReset stS).regs t.regs := by
    haveI := s3V2Leaves_of_remaining
    haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
      s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
    exact rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
      (IsaWitness.Release.Export.CycleKeepsUserSplitPT.runScopePT B.H B.hRS) (IsaWitness.Release.Export.CycleKeepsUserSplitPT.retryScopePT B.H B.hRT)
      B.hfetch hav B.hK B.hP hcyc
  obtain ⟨chip, os, run, cs, emu, up⟩ := S3EntryOfFrame.entry_of_frame B hav hcyc
  have hb := readsBacked_taken ti2 c2' (readsBacked_taken ti1 c1 readsBacked)
  have hfeat := IsaWitness.Release.Export.TwoRunCycleKeep.feat_keep B hav hcyc
  have hc0 : cfgAt stS 0x80#64 = cfgAt stS 0#64 := cfgAt_low 0x80 (by omega)
  obtain ⟨c0, hc0'⟩ : ∃ c0, cfgAt stS 0#64 = some c0 := Option.isSome_iff_exists.mp (total _)
  have hreg := (IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree (hc0.trans hc0') hag)
  have hpcR : (seeReset t).regs._PC = 0x84#64 := hpc
  have hIn : InScope (seeReset stS) (seeReset stS).regs._PC acc c := by
    cases B.H.tr <;> assumption
  rw [hst] at hIn
  have hoa : c.oaBits < 56 := by
    obtain ⟨c', acc', -, hIn', hoa'⟩ := cfg0
    have e := hIn.cfg.symm.trans hIn'.cfg
    cases e; exact hoa'
  have hdesc : ∀ a ∈ (translate c (memOf (seeReset t)) fetchAccess
      (seeReset t).regs._PC).reads, ∀ i < 8,
      ((seeReset t).mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
    have e : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by
      rw [c2', c1, hpcR, show (0x84#64 : BitVec 64) = BitVec.ofNat 64 0x84 from rfl,
        cfgAt_low 0x84 (by omega), ← hc0, ← pc]
      exact hIn.cfg
    exact hb _ c e fetchAccess
  refine ⟨t, hc, hpc, hg, hview, hres, ?_, fun i hi => ?_, hb, ?_, ?_, ?_, chip, os, run, cs, emu,
    up, ?_, IsaWitness.Release.Export.SvebM1b.next_btypeNext hcyc, ⟨by rw [hfeat]; decide +kernel,
      by rw [hfeat]; decide +kernel⟩,
    ⟨by rw [hfeat]; decide +kernel, by rw [hfeat]; decide +kernel, by rw [hfeat]; decide +kernel⟩,
    ?_, IsaWitness.Release.Export.TwoRunCycleKeep.enc_a64 B hav hcyc⟩
  · exact (IsaWitness.Cycle.Proof.User.Translation.read_map_taken ti2 c2').1
      ((IsaWitness.Cycle.Proof.User.Translation.read_map_taken ti1 c1).1 readDescDisjoint)
  · exact IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken ti2 c2'
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken ti1 c1 (normalLeaf i hi))
  · rw [hreg.1]; exact regime
  · rw [show Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get stS.regs from
      hreg.2.1]
    exact tge
  · rw [show Register.SCR_EL3.get (seeReset t).regs = Register.SCR_EL3.get stS.regs from
      hreg.2.2]
    exact irq
  · exact IsaWitness.Release.Export.S3RebuildFromFrame.hcfg B hraw hcyc hoa
      (by rw [hpcR, hst, pc]; decide) hdesc
  · have h := congrArg (fun q : Regs => Register.__tlb_enabled.get q)
      (next_agree B hav hcyc (.bBool .__tlb_enabled) (tc_sub (.bBool .__tlb_enabled)
        (by decide +kernel)))
    simp only [Loc.copy, Register.__tlb_enabled, Regs.ref_Bool, seeReset] at h
    exact h.symm.trans (by decide +kernel : Register.__tlb_enabled.get stS.regs = false)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealLdp
