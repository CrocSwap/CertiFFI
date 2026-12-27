/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinMem
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LaunchView
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecLoad
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
open IsaWitness.Release.Export.Walk (AtExec)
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
open CertiFFI.Programs.Signer.Runtime.Seal
open ProgramWitness ArchWitness IsaWitness.Std.Mem.Store

def Marked (s : State) (v : BitVec 64) : Prop :=
  ∀ c, cfgAt s v = some c → ∀ l a d t,
    (translate c (memOf s) ArchWitness.rd v).leaf = some (l,a,d,t) →
      d.toNat.testBit 10 = true ∧ d.toNat.testBit 51 = false

theorem markedInitial {v : BitVec 64} (h : mapped v) : Marked (seeReset state) v := by
  rw [resetState]
  obtain ⟨m,hm,_⟩ := (readback v h).2
  have hv := (present hm).1
  have pc := (mapping hm).2.2.1
  obtain ⟨c,cfg,hc,tb⟩ := lowConfig hv
  intro b e l a d t hl
  rw [cfg] at e
  cases e
  rw [(translations hc tb hv pc ArchWitness.rd).1] at hl
  cases hl
  have f := ArchWitness.facts hc hv pc
  exact ⟨f.af, f.dbm⟩

theorem Marked.hop {s t : State} {v : BitVec 64} (h : Marked s v) (k : Step.Hop s t) :
    Marked t v := by
  intro c hc l a d z e
  rw [k.2] at hc
  obtain ⟨d0,h0,step⟩ := IsaWitness.Release.Export.SvebLeafFlags.leaf_step c (memOf s) (memOf t) _ v
    (fun y hy => k.1.2.2.1 v c _ hc y hy) l a d z e
  obtain ⟨af,db⟩ := h c hc l a d0 z h0
  exact ⟨step.2.1 af,(step.1 51 (by decide) (by decide)).trans db⟩

theorem Marked.walk {s t : State} {v : BitVec 64} (h : Marked s v) (k : Walks s t) :
    Marked t v := by
  induction k with
  | refl => exact h
  | snoc _ e ih => exact ih.hop e

theorem Marked.clean {s : State} {v : BitVec 64} (h : Marked s v) :
    ((readAt? s v true).getD (0,none)).2 = none := by
  unfold readAt?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c =>
    specialize h c cfg
    simp only [Option.bind_eq_bind,Option.bind_some]
    unfold ArchWitness.rd at h
    unfold translate at h ⊢
    split
    · rfl
    · rename_i no
      cases w : c.walkFrom (memOf s) v 4 c.startLevel c.tableBase0 {} with
      | mk rs out =>
        cases out with
        | error e => cases e; rfl
        | ok y =>
          obtain ⟨l,a,d,t⟩ := y
          have af : d.toNat.testBit 10 = true := by
            apply And.left (b := d.toNat.testBit 51 = false)
            apply h l a d t
            rw [ite_eq_right no,w]
          cases hr : (c.el0Perms t d.toNat).r <;>
            simp [okResult,ArchWitness.unchanged _ af,af,hr]

theorem Marked.cleanWrite {s : State} {v : BitVec 64} (h : Marked s v) :
    ((IsaWitness.Std.ArchExport.Mem.Store.writeAt? s v true).getD (0,none)).2 = none := by
  unfold IsaWitness.Std.ArchExport.Mem.Store.writeAt?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c =>
    specialize h c cfg
    simp only [Option.bind_eq_bind,Option.bind_some]
    unfold ArchWitness.rd at h
    unfold translate at h ⊢
    split
    · rfl
    · rename_i no
      cases w : c.walkFrom (memOf s) v 4 c.startLevel c.tableBase0 {} with
      | mk rs out =>
        cases out with
        | error e => cases e; rfl
        | ok y =>
          obtain ⟨l,a,d,t⟩ := y
          have facts : d.toNat.testBit 10 = true ∧ d.toNat.testBit 51 = false := by
            apply h l a d t
            have hn : ¬ (c.epd || c.vaOutOfRange ⟨false,true,false,true⟩ v || c.e0pd) = true := no
            rw [ite_eq_right hn,w]
          obtain ⟨af,db⟩ := facts
          cases hr : (c.el0Perms t d.toNat).w <;>
            simp [okResult,ArchWitness.unchanged _ af,af,hr,Cfg.dbmWritable,db]

theorem Visit.atMarked {s : State} {p : Point} {m : Bytes} {goal : BitVec 64}
    (h : Visit (layout goal) state p m s)
    {v : BitVec 64} (mp : mapped v) (a : State) (hit : AtExec s p.word a) (see : Int) :
    Marked { a with regs := Register.SEE.set see a.regs } v := by
  obtain ⟨f,y,hit⟩ := hit
  obtain ⟨_,_,_,B⟩ := h.track.ready.start
  obtain ⟨ti,cfg,_⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) hit
  have af := ((markedInitial mp).walk h.track.walks).hop (t := a) ⟨ti,cfg⟩
  intro c hcfg
  rw [IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt] at hcfg
  exact af c hcfg

theorem Visit.qView {s : State} {p : Point} {m : Bytes} {goal : BitVec 64}
    (h : Visit (layout goal) state p m s)
    {see : Int} {v : BitVec 64} {d : BitVec 128}
    (rd : Reads (layout goal) m v 16 d)
    (al : isAligned v 16 = true) (lo : v.toNat + 16 ≤ 2^55) :
    QView s p.word see v d := by
  refine ⟨h.content.view rd,h.normal rd,al,lo,?_⟩
  intro a hit i hi
  have mp : mapped (v + BitVec.ofNat 64 i) :=
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp rd i (List.mem_range.mpr hi))).1
  exact (h.atMarked mp a hit see).clean
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
