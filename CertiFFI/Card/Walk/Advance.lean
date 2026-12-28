/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Line
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.NextAt
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import IsaWitness.Release.Export.SvebLeafFlags
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop formAvoidsOkPL_append_left next_btypeNext next_btype_s3)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

def Small (s : State) := ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56

structure FetchAt (s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  aligned : pc.toNat % 4 = 0
  static : LineCert.WordStatic w
  image : ∃ img, Step.CodeImg (seeReset s) pc 4 img ∧ codeWord (img 0) (img 1) (img 2) (img 3) = w

structure Continues (w : BitVec 32) : Prop where
  av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ btLocs) w
  ne : w.extractLsb' 12 20 ≠ eretTop

theorem FetchAt.keep {s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (ft : FetchAt s p v) (r : Ready s pc w) (cyc : UserCycle Rat fullInventory s t)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (fr : ∀ i < 4, el0ReadByte? (seeReset t) (p + BitVec.ofNat 64 i) =
      el0ReadByte? (seeReset s) (p + BitVec.ofNat 64 i)) : FetchAt t p v := by
  obtain ⟨c, a, f, B⟩ := r.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  obtain ⟨img, hi, hw⟩ := ft.image
  exact ⟨ft.aligned, ft.static, img, Step.CodeImg.keep h1 h2 fr hi, hw⟩

theorem Ready.advance {s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (r : Ready s pc w) (sm : Small s) (hw : Continues w)
    (cyc : UserCycle Rat fullInventory s t) (hp : t.regs._PC = p)
    (half : p.getLsbD 55 = pc.getLsbD 55) (ft : FetchAt t p v) :
    Ready t p v ∧ Small t ∧ t.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨c, a, f, B⟩ := r.start
  have av := formAvoidsOkPL_append_left hw.av
  have ag := next_agree B av cyc
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg ag
  have q : QuietPend (seeReset t).regs := by
    have hreg : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get s.regs := hh
    refine ⟨?_, by rw [hreg]; exact r.quiet.2⟩
    rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono cyc with h | h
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
  have scope := hcfg_next B av cyc (sm c cfg) half' (by rw [pt] at cfg' ⊢; exact back c cfg')
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) (img 0) (img 1) (img 2) (img 3) :=
    ⟨scope, by rw [pt]; exact ft.aligned, by rw [pt]; exact code, cls, l, i, e, k, retry⟩
  refine ⟨⟨hp, cyc.2.2.2, q, next_btypeNext cyc, ft.aligned, ⟨_, _, _, _, eq, code⟩,
    fun j hj => hi.backed hj, ?_⟩, ?_, (next_btype_s3 B hw.av hw.ne cyc).trans r.next⟩
  · rw [← eq]
    exact S3RebuildMem.s3RebuildFull B av cyc N
  · intro d hd
    change cfgAt (seeReset t) (seeReset t).regs._PC = some d at hd
    rw [cfg'] at hd
    cases hd
    exact sm c cfg

theorem Ready.advanceWithBti {s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (r : Ready s pc w) (sm : Small s)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (bt : BranchOk t)
    (cyc : UserCycle Rat fullInventory s t) (hp : t.regs._PC = p)
    (half : p.getLsbD 55 = pc.getLsbD 55) (ft : FetchAt t p v) :
    Ready t p v ∧ Small t ∧ BranchOk t := by
  obtain ⟨c, a, f, B⟩ := r.start
  have ag := next_agree B av cyc
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg ag
  have q : QuietPend (seeReset t).regs := by
    have hreg : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get s.regs := hh
    refine ⟨?_, by rw [hreg]; exact r.quiet.2⟩
    rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono cyc with h | h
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
  have scope := hcfg_next B av cyc (sm c cfg) half' (by rw [pt] at cfg' ⊢; exact back c cfg')
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) (img 0) (img 1) (img 2) (img 3) :=
    ⟨scope, by rw [pt]; exact ft.aligned, by rw [pt]; exact code, cls, l, i, e, k, retry⟩
  refine ⟨⟨hp, cyc.2.2.2, q, next_btypeNext cyc, ft.aligned, ⟨_, _, _, _, eq, code⟩,
    fun j hj => hi.backed hj, ?_⟩, ?_, bt⟩
  · rw [← eq]
    exact S3RebuildMem.s3RebuildFull B av cyc N
  · intro d hd
    change cfgAt (seeReset t) (seeReset t).regs._PC = some d at hd
    rw [cfg'] at hd
    cases hd
    exact sm c cfg
end CertiFFI.Card.Walk
end
