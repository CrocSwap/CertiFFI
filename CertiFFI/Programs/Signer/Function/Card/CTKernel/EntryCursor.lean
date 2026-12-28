/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Walk.DirectReady
import CertiFFI.Card.Bridge.Release.Export.UserSveReached

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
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

/-- Static correspondence of all walk sites with the loaded text. -/
structure EntryText (L : CtKernelLayout) (img : CtKernelImage) (E : Env) : Prop where
  first : ∃ w, E.code (L.textBase + BitVec.ofNat 64 L.envOff) w
  sites : ∀ pc w, E.code pc w → LineCert.WordStatic w ∧
    ∃ i, i + 4 ≤ L.textLen ∧ i % 4 = 0 ∧ pc = L.textBase + BitVec.ofNat 64 i ∧
      codeWord (img.codeByte i) (img.codeByte (i+1)) (img.codeByte (i+2)) (img.codeByte (i+3)) = w

theorem CtSignX.fetch (x : CtSignX L a img F sk msg nd r k s) (text : EntryText L img E)
    {pc : VA} {w : BitVec 32} (site : E.code pc w) : FetchAt s pc w := by
  obtain ⟨st,i,fit,align,rfl,word⟩ := text.sites pc w site
  refine ⟨?_,st,fun j => img.codeByte (i+j),?_,word⟩
  · have := L.text_align
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have code : ctCodeScope L (L.textBase + BitVec.ofNat 64 (i+j)) := ⟨_,by omega,rfl⟩
    refine ⟨?_,?_,x.system.walks _ code⟩
    · rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
      exact x.user.codeBytes _ (by omega)
    · exact (WalkFrame.reset s).fetch _ ▸ x.resident.fetch _ code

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


private theorem readyAt {pc : BitVec 64} {w : BitVec 32}
    (h : CtSignEntryMemOS L a F s) (os : OsMaintainedPremises (seeReset s)) (atPC : s.regs._PC = pc) (q : QuietPend s.regs)
    (bn : Register.BTypeNext.get (seeReset s).regs = 0#2)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false)
    (ft : FetchAt s pc w)
    (cfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
      InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56) :
    Ready s pc w ∧ Small s := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset s).regs._PC = pc := atPC
  have N : NextWordFacts fullInventory (seeReset s) (img 0) (img 1) (img 2) (img 3) :=
    ⟨cfg, by rw [p]; exact ft.aligned, by rw [p]; exact code, cls,l,i,e,k,retry⟩
  refine ⟨⟨atPC,h.run.el0,q,bn,ft.aligned,⟨_,_,_,_,eq,code⟩,
    fun j hj => hi.backed hj,?_⟩,?_⟩
  · rw [← eq]
    exact S3RebuildStart.start_of_entry h.chip os h.run h.cfgScope h.emu h.user N
      (by simp [ls]) (fun _ _ hw => hw)
  · obtain ⟨c,_,_,scope,small⟩ := cfg
    intro d hd
    change cfgAt (seeReset s) (seeReset s).regs._PC = some d at hd
    rw [scope.cfg] at hd
    cases hd
    exact small

end

theorem CtSignX.atEntry (x : CtSignX L a img F sk msg nd r k s)
    (facts : CoreFacts s.regs) (text : EntryText L img E)
    (bt : (seeReset s).regs.PSTATE.BTYPE = 0#2) (backing : DataMemoryBacked (seeReset s)) :
    At E (L.textBase + BitVec.ofNat 64 L.envOff) s := by
  have ls : featureAt (seeReset s).regs .FEAT_LS64 = false := by
    have h : featureAt s.regs .FEAT_LS64 = false := facts.get (by simp [claimRows])
    exact h
  have h := x.system
  have o := h.os
  have os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s) :=
    ⟨o.software,o.debugOff,o.catchQuiet,o.cycleReady,o.syncCfg,o.memCfg,o.pmuUserOff,
      o.noStep,backing⟩
  obtain ⟨w,first⟩ := text.first
  have ready := readyAt h os x.user.pc x.env.pending h.btypeNext ls (x.fetch text first) h.cfg0
  exact ⟨x.user.pc,w,first,ready.1,ready.2,.inl bt,h.rdd,fun _ _ site => x.fetch text site⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
