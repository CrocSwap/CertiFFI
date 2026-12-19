/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.DirectReady
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open S3Rebuild S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

structure Track (L : Layout) (origin s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  ready : Ready s pc w
  small : Small s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  image : ∀ p v, L.code p v → FetchAt s p v
  pages : RegionView L (seeReset s)
  walks : Walks (seeReset origin) (seeReset s)
  controls : Agree rebuildLocs (seeReset origin).regs (seeReset s).regs

theorem Track.agree {L : Layout} {o s t : State} {pc : BitVec 64} {w : BitVec 32}
    (tr : Track L o s pc w) (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t) : Agree rebuildLocs (seeReset s).regs t.regs := by
  obtain ⟨_, _, _, B⟩ := tr.ready.start
  exact rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT) B.hfetch av B.hK B.hP cyc

theorem Track.advance {L : Layout} {o s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (tr : Track L o s pc w) (cyc : UserCycle Rat fullInventory s t)
    (direct : Agree rebuildLocs (seeReset s).regs t.regs)
    (hp : t.regs._PC = p) (half : p.getLsbD 55 = pc.getLsbD 55)
    (site : L.code p v) (fr : TextFrame L s t) : Track L o t p v := by
  have r := tr.ready
  obtain ⟨c, a, f, B⟩ := r.start
  obtain ⟨hk, hu, ag⟩ := keptDirect B cyc direct
  obtain ⟨x, h1, h2, db⟩ := hopsDirect B cyc ag
  have image : ∀ q b, L.code q b → FetchAt t q b := by
    intro q b h
    obtain ⟨al, st, img, hi, eq⟩ := tr.image q b h
    refine ⟨al, st, img, Step.CodeImg.keep h1 h2 ?_ hi, eq⟩
    intro i hi
    rw [el0ReadByte_seeReset]
    exact fr q b h i hi
  have ft := image p v site
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  obtain ⟨_, hh, _⟩ := CardJoinKit.host_of_rebuildAgree cfg ag
  have q : QuietPend (seeReset t).regs := by
    have hreg : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get s.regs := hh
    refine ⟨?_, by rw [hreg]; exact r.quiet.2⟩
    rcases GicPendingMono.instrCycle_gicPendingMono cyc with h | h
    · exact h
    · exact h.trans r.quiet.1
  have half' : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    change t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
    rw [hp, r.atPC, half]
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c :=
    (cfgAt_of_agree ag _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) _ _ half').trans cfg)
  obtain ⟨img, hi, eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have back := hi.backed (k := 0) (by decide)
  simp only [BitVec.add_zero] at back
  have pt : (seeReset t).regs._PC = p := hp
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨hk.ready.cfg.debugOff,
      ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.noAArch32Above,
       hk.ready.securityEncoding, hk.ready.aa64el0, hk.ready.census.pmuCounters⟩,
      hk.ready.cfg.cycleReady, next_noReset B cyc⟩,
     (cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)).nonSecure⟩
  obtain ⟨acc, ha, scope⟩ := fetchScopeAt ce cfg' (by rw [pt] at cfg' ⊢; exact back c cfg')
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) (img 0) (img 1) (img 2) (img 3) :=
    ⟨⟨c, acc, ha, scope, tr.small c cfg⟩, by rw [pt]; exact ft.aligned, by rw [pt]; exact code,
      cls, l, i, e, k, retry⟩
  refine ⟨⟨hp, cyc.2.2.2, q, next_btypeNext cyc, ft.aligned, ⟨_, _, _, _, eq, code⟩,
    fun j hj => hi.backed hj, ?_⟩, ?_, h2.rdd (h1.rdd tr.sep), image,
    (tr.pages.hop h1).hop h2, .snoc (.snoc tr.walks h1) h2, agree_comp tr.controls ag⟩
  · rw [← eq]
    exact restart B cyc ag hk hu h2 db N
  · intro d hd
    change cfgAt (seeReset t) (seeReset t).regs._PC = some d at hd
    rw [cfg'] at hd
    cases hd
    exact tr.small c cfg

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
