/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Start
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Point
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (extraKept_refl)
open IsaWitness.Release.Export.Walk (Ready)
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
open ProgramWitness ArchWitness IsaWitness.Release.Export.CodeFetchView

def layout (goal : BitVec 64) : Layout where
  goal := goal
  code := fun p w => p.toNat + 4 ≤ 0x20000000 ∧ FetchAt state p w
  low := fun _ _ h => h.1
  mapped := fun p => (pageClass (page p)).isSome
  bound := fun _ h => Nat.lt_trans (mapped_low h) (by decide)
  writable := fun p => (pageClass (page p)).isSome && wr p

theorem layoutEdge {goal : BitVec 64} {p q : Point}
    (before : p.pc ≠ goal) (half : q.pc.getLsbD 55 = p.pc.getLsbD 55)
    (low : q.pc.toNat + 4 ≤ 0x20000000) (aligned : q.pc.toNat % 4 = 0)
    (st : LineCert.WordStatic q.word)
    (text : (List.range 4).all (fun i =>
      pageClass (page (q.pc + BitVec.ofNat 64 i)) == some (false,true)) = true)
    (bytes : Nat → BitVec 8)
    (eq : ∀ i < 4, virtualByte (q.pc + BitVec.ofNat 64 i) = bytes i)
    (word : codeWord (bytes 0) (bytes 1) (bytes 2) (bytes 3) = q.word) :
    Edge (layout goal) p q := by
  refine ⟨before,half,low,aligned,st,_,codeImage (fun i hi =>
    beq_iff_eq.mp (List.all_eq_true.mp text i (List.mem_range.mpr hi))),?_⟩
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact word

theorem initialVisit (goal : BitVec 64) {p : Point}
    (pc : p.pc = entry) (word : p.word = firstWord) (st : LineCert.WordStatic p.word)
    (gpr : state.regs.gpr = p.gpr) (sp : state.regs.SP_EL0 = p.sp)
    (fl : p.flags = none) (v0 : p.q0 = none) (v1 : p.q1 = none) :
    Visit (layout goal) state p virtualByte state := by
  have r : Ready state p.pc p.word := by
    rw [pc,word]
    exact ArchWitness.ready (word ▸ st)
  refine ⟨⟨r,small,separate,fun _ _ h => h.2,⟨?_,fun _ h => normalMapped h,wna⟩,
    .refl _,IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _⟩,gpr,sp,by simp [fl],by simp [VecAt,v0,v1],
    fun _ => by decide +kernel,extraKept_refl _,(fun _ h => readMapped h),fun _ _ => rfl⟩
  intro a ha
  change ((pageClass (page a)).isSome && wr a) = true at ha
  rw [Bool.and_eq_true] at ha
  exact writeMapped ha.1 ha.2
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
