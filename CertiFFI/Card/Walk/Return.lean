/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Step
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Keeps
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (next_btypeNext)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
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

open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry KitMem
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (Resumes)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

theorem Walks.keeps {s t : State} (p : Walks s t) : Step.Keeps s t := by
  induction p with
  | refl => exact .refl _
  | snoc _ hop ih => exact ih.trans (.of_hop hop)

namespace Table
variable {a : Table} {s₀ s t : State} {i : Nat}

structure ReturnSite (a : Table) (s₀ : State) : Prop where
  lr : a.ret = s₀.regs.gpr[30]
  aligned : a.ret.toNat % 4 = 0
  low : a.ret.toNat + 4 ≤ 2^55
  clear : ∀ j < 4, ¬ TagClosed a.writes (a.ret + BitVec.ofNat 64 j)

/-- Returning itself requires no caller fetch. The rebuild obligation is
conditional on the caller supplying its actual backed word at the entry. -/
structure Returned (a : Table) (s₀ t : State) : Prop where
  run : a.Run a.len s₀ t
  pc : t.regs._PC = a.ret
  el : t.regs.PSTATE.EL = 0#2
  bt : t.regs.PSTATE.BTYPE = 0#2
  quiet : QuietPend t.regs
  resumes : Resumes Rat fullInventory s₀ t

theorem At.finish (h : a.At s₀ i s) (good : a.Valid) (last : i+1 = a.len)
    (prev : a.Run i s₀ s) (site : a.ReturnSite s₀)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid (a.word i))
    (bt : t.regs.PSTATE.BTYPE = 0#2)
    (e : a.Effect s t) (pc : t.regs._PC = a.ret) : a.Returned s₀ t := by
  have hi : i < a.len := by omega
  have run := prev.append (h.one good hi av e)
  obtain ⟨c,acc,_,B⟩ := h.cur.ready.start
  have hin : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  have ag := next_agree B av e.cycle
  refine ⟨last ▸ run,pc,e.cycle.2.2.2,bt,?_,next_btypeNext e.cycle,?_⟩
  · obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg ag
    have hreg : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := hh
    refine ⟨?_, by rw [hreg]; exact h.cur.ready.quiet.2⟩
    rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono e.cycle with hq | hq
    · exact hq
    · exact hq.trans h.cur.ready.quiet.1
  intro e0 e1 e2 e3 st code back
  rw [← site.lr] at code back
  have low := site.low
  have img := Step.CodeImg.keepK run.walk.keeps (fun j hj => by
    rw [el0ReadByte_seeReset,el0ReadByte_seeReset]
    refine run.frame _ (IsaWitness.Release.Export.KitMem.Untagged.low (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)) (site.clear j hj)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega) (Step.codeImg4 code back)
  have pt : (seeReset t).regs._PC = a.ret := pc
  have half : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    change t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
    rw [pc,h.pc,good.half hi]
    exact (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by omega)).low
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c :=
    (cfgAt_of_agree ag _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) _ _ half).trans cfg)
  have bytes := img.codeAt (k := 0) (by decide)
  have desc := img.backed (k := 0) (by decide)
  simp only [BitVec.add_zero] at bytes desc
  have scope := hcfg_next B av e.cycle (h.cur.small c cfg) half
    (by rw [pt] at cfg' ⊢; exact desc c cfg')
  obtain ⟨cls,l,d,f,k,retry,_,_⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) e0 e1 e2 e3 :=
    ⟨scope,by rw [pt]; exact site.aligned,by rw [pt]; exact bytes,cls,l,d,f,k,retry⟩
  exact ⟨S3RebuildMem.s3RebuildFull B av e.cycle N,N⟩

end Table
end CertiFFI.Card.Walk
end
