/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCursor
public import CertiFFI.Card.Walk.Redirect
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Walk.DirectReady
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Entry.Transfer

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildLocs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Chip

section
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
open CertiFFI.Card.Walk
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
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3RebuildMem
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl


variable (h : CtSignEntryMemOS L a F s) (p : VA) (g : Vector (BitVec 64) 31) (sp : VA)
local notation "u" => seeReset (redirectAt s p g sp)
set_option maxHeartbeats 2000000

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl)
open IsaWitness.Std.TwoRun


private theorem agreeRedirect (src : State) (ls : List Loc)
    (safe : ∀ l ∈ ls, (Loc.field ._PC).overlaps l = false ∧
      (Loc.field .SP_EL0).overlaps l = false ∧ ∀ i, (Loc.gpr i).overlaps l = false) : Agree ls (seeReset src).regs (seeReset (redirectAt src p g sp)).regs := by
  intro l hl
  have eq := safe l hl
  have r := (agree_refl (r := (seeReset (redirectAt src p g sp)).regs) (l := l)) l (.head _)
  cases l with
  | gpr i => exact absurd (eq.2.2 i) (by simp [Loc.overlaps])
  | field f => cases f <;> first | exact r | exact absurd eq.1 (by decide) | exact absurd eq.2.1 (by decide)
  | pstate f => cases f <;> exact r
  | _ => exact r

theorem redirectAgree (src : State) : Agree rebuildLocs (seeReset src).regs (seeReset (redirectAt src p g sp)).regs :=
  agreeRedirect p g sp src _ (by decide +kernel)

theorem redirectFrame (src : State) : WalkFrame (seeReset src) (seeReset (redirectAt src p g sp)) :=
  ⟨cfgAt_of_agree (a := seeReset src) (b := seeReset (redirectAt src p g sp)) (redirectAgree p g sp src),fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ h => h,fun _ _ _ _ h => h⟩

theorem redirectFetch {q : VA} {w : BitVec 32} (ft : FetchAt s q w) :
    FetchAt (redirectAt s p g sp) q w := by
  obtain ⟨al,st,img,hi,hw⟩ := ft
  refine ⟨al,st,img,?_,hw⟩
  intro i lt
  obtain ⟨rd,fe,bk⟩ := hi i lt
  have fr := redirectFrame p g sp s
  refine ⟨?_,by rw [fr.fetch]; exact fe,fun c hc => bk c ((fr.cfg _).symm.trans hc)⟩
  unfold el0ReadByte?
  rw [fr.cfg]
  exact rd

theorem redirectHop (src : State) : Step.Hop (seeReset src) (seeReset (redirectAt src p g sp)) :=
  ⟨⟨rfl,fun _ ne => (ne rfl).elim,
     fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩,
     fun _ hi => hi⟩,(redirectFrame p g sp src).cfg⟩

theorem CtSignX.atRedirect (x : CtSignX L a img F sk msg nd r k s)
    (facts : CoreFacts s.regs) (text : EntryText L img E) (good : E.Safe)
    {w : BitVec 32} (site : E.code p w) :
    At E p (redirectAt s p g sp) := by
  have ls : featureAt (u).regs .FEAT_LS64 = false := by
    have h : featureAt s.regs .FEAT_LS64 = false := facts.get (by simp [claimRows])
    exact h
  have h := x.system
  have base : CertiFFI.Card.Entry.Facts (seeReset s) :=
    ⟨h.host,h.chip,h.os,h.run,h.cfgScope,h.emu,h.user,h.cfg0⟩
  have ft := redirectFetch p g sp (x.fetch text site)
  obtain ⟨img,hi,eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have back := hi.backed (k := 0) (by decide)
  simp only [BitVec.add_zero] at back
  have half : p.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    obtain ⟨_,entry⟩ := text.first
    change _ = s.regs._PC.getLsbD 55
    rw [x.user.pc,good.half entry,good.half site]
  have hop := redirectHop p g sp s
  have facts : CertiFFI.Card.Entry.Facts u := base.transferInitSp
    (pc := p) (g := g) (sp := sp) (dit := (seeReset s).regs.PSTATE.DIT)
    rfl (redirectAgree p g sp s) hop.1 half back
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have N : NextWordFacts fullInventory u (img 0) (img 1) (img 2) (img 3) :=
    ⟨facts.cfg0,ft.aligned,code,cls,l,i,e,k,retry⟩
  refine ⟨rfl,w,site,⟨rfl,facts.run.el0,x.env.pending,h.btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,code⟩,fun j hj => hi.backed hj,?_⟩,?_,.inl h.btype,hop.rdd h.rdd,
    fun _ _ placed => redirectFetch p g sp (x.fetch text placed)⟩
  · rw [← eq]
    exact S3RebuildStart.start_of_entry facts.chip facts.os facts.run facts.cfgScope facts.emu
      facts.user N (by simp [ls]) (fun _ _ hw => hw)
  · obtain ⟨c,_,_,scope,small⟩ := facts.cfg0
    intro d hd
    change cfgAt u (u).regs._PC = some d at hd
    rw [scope.cfg] at hd
    cases hd
    exact small

end
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
