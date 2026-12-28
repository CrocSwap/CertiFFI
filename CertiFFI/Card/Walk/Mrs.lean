/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CallFrames
public import IsaWitness.Release.Export.TwoRunRegAgree
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.Unscaled
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 eretTop hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Forms.System.Missing11
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

theorem mrs {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (rt : BitVec 5) (cf : classifyForm w = some Mrs.form)
    (enc : Mrs.encode (Step.tpidrFields rt) = w) (dst : rt.toNat < 31)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s) (fg : Step.FgtTpidrOff (seeReset s).regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t rt (Register.TPIDR_EL0.get s.regs) ∧
      Agree rebuildLocs (seeReset s).regs t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧ ∀ i : ArmFull.Bank_BitVec_64, Loc.bBitVec_64 i ∈ fpLocs →
      t.regs.bank_BitVec_64 i = s.regs.bank_BitVec_64 i := by
  obtain ⟨c, ac, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hb : ∀ a : State, AtExec s w a → ∀ z : State,
      z.regs = Register.SEE.set Mrs.form.seeIndex a.regs → btiFault z = false := by
    rintro a ⟨sf, draw, reach⟩ z ez
    have h := site_bti hS4 Mrs.form.seeIndex B.H reach bt
    unfold btiFault at h ⊢
    rw [ez]; exact h
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r nr
    (Step.mrsTpidr_arm I₀ rfl hS4 H w cf rt enc hb fg)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have fw := hfw_of_fetch B.hfetch
  obtain ⟨ag, ty⟩ := Step.mrsTpidr_frame I₀ rfl hS4 H w cf rt enc hb fg cyc fw dst ne hend
  obtain ⟨hp, hg, a, ⟨sf, draw, reach⟩, hm⟩ := Step.mrsTpidr_gpr I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w fw cf rt enc hb fg hend
  have hf := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal hS4 H reach sep hm
    (cfgAt_of_agree ag)
  have both : UserKeptV1 s.regs t.regs ∧ ∀ i : ArmFull.Bank_BitVec_64, Loc.bBitVec_64 i ∈ fpLocs →
      t.regs.bank_BitVec_64 i = s.regs.bank_BitVec_64 i := by
    obtain ⟨_, hout, hnexc, _⟩ := cyc
    cases hout with
    | exc cls h => exact absurd h (hnexc cls)
    | instr v sFetch u e b d cs hform hfetch hexec hmid he _ =>
      have hw := fw _ _ hfetch
      subst v
      have ha := hend u e b d cs hform hexec
      obtain ⟨sF, drawn, hre⟩ := hexec
      obtain ⟨y, ok, _, eq⟩ := Step.mrsTpidr_exec I₀ rfl hS4 H w cf rt enc hb fg hre hform
      have run : (cs.prog Rat d.fields).run e = .ok () b := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [ok] at h; cases h
      have last := ha run
      rw [ok] at run
      cases run
      have proj : projRegs u = projRegs (seeReset s) := congrArg UserRegsSve.toUserRegs
        (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.2.2.2.2.2
      have cp1 : Agree fpLocs (seeReset s).regs u.regs :=
        IsaWitness.Std.Cycle.InstrFrame.reachExec_agree (by decide +kernel) hS4 (reachFetchHyp B.H) hre
      refine ⟨?_,?_⟩
      case refine_2 =>
        intro i hi
        have sep : ∀ l ∈ fpLocs, ∀ y ∈ InstrFrame.endFp, y.overlaps l = false := by decide +kernel
        have cp2 := last _ (sep _ hi)
        rw [eq] at cp2
        exact (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 cp2 (reg := i) (.head _)).symm.trans
          (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 cp1 (reg := i) hi).symm
      refine IsaWitness.Release.Export.KitBranch.userKeptV1_cycle proj (reach_regs hS4 H hre).2.2 r.el ?_ last
      rw [eq]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have kept := both.1
  exact ⟨t, cyc.1, cyc.2.2.2, ⟨cyc, logged cyc.1, kept, hp, hg,
    ⟨kept.1.2.2.1, kept.1.2.2.2.1, kept.1.2.2.2.2.1, kept.1.2.2.2.2.2.1⟩, fun q _ => hf q⟩,
    ag, ty.trans r.next,both.2⟩
end CertiFFI.Card.Walk
end
