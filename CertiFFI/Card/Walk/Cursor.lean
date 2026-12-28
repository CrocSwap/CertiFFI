/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Walk.Readback
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_trans formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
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
/-- Instruction bytes used by this execution. These addresses need not be contiguous. -/
abbrev Text := BitVec 64 → BitVec 32 → Prop

structure Cursor (code : Text) (s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  ready : Ready s pc w
  small : Small s
  bt : BranchOk s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  image : ∀ p v, code p v → FetchAt s p v

/-- Translation steps from the initial state to a chunk boundary. -/
inductive Walks : State → State → Prop where
  | refl (s : State) : Walks s s
  | snoc {s t u : State} (front : Walks s t) (hop : Step.Hop t u) : Walks s u

theorem Walks.trans {s t u : State} (h : Walks s t) (k : Walks t u) : Walks s u := by
  induction k with
  | refl => exact h
  | snoc _ hop ih => exact .snoc ih hop

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

theorem Cursor.advance {code : Text} {s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (cyc : UserCycle Rat fullInventory s t)
    (hp : t.regs._PC = p) (half : p.getLsbD 55 = pc.getLsbD 55) (next : code p v)
    (frame : ∀ q b, code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i)) :
    Cursor code t p v ∧ Walks (seeReset s) (seeReset t) := by
  have av := formAvoidsOkPL_append_left hw.av
  have img : ∀ q b, code q b → FetchAt t q b := by
    intro q b hb
    apply (cur.image q b hb).keep cur.ready cyc av
    intro i hi
    rw [el0ReadByte_seeReset]; exact frame q b hb i hi
  obtain ⟨r, sm, bt⟩ := CertiFFI.Card.Walk.Ready.advance cur.ready cur.small hw cyc hp half (img _ _ next)
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  exact ⟨⟨r, sm, bt, h2.rdd (h1.rdd cur.sep), img⟩, .snoc (.snoc (.refl _) h1) h2⟩

theorem Cursor.advanceWithBti {code : Text} {s t : State} {pc p : BitVec 64} {w v : BitVec 32}
    (cur : Cursor code s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t)
    (hp : t.regs._PC = p) (half : p.getLsbD 55 = pc.getLsbD 55)
    (bt : BranchOk t) (next : code p v)
    (frame : ∀ q b, code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i)) :
    Cursor code t p v ∧ Walks (seeReset s) (seeReset t) := by
  have img : ∀ q b, code q b → FetchAt t q b := by
    intro q b hb
    apply (cur.image q b hb).keep cur.ready cyc av
    intro i hi
    rw [el0ReadByte_seeReset]; exact frame q b hb i hi
  obtain ⟨r, sm, bt'⟩ := CertiFFI.Card.Walk.Ready.advanceWithBti cur.ready cur.small av bt cyc hp half (img _ _ next)
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  exact ⟨⟨r, sm, bt', h2.rdd (h1.rdd cur.sep), img⟩, .snoc (.snoc (.refl _) h1) h2⟩

theorem Cursor.guard {code : Text} {s : State} {pc : BitVec 64} {w : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) :
    RegGuard s w := ⟨cur.small, nr, formAvoidsOkPL_append_left hw.av, cur.bt, cur.sep⟩

/-- A no-write chunk preserves all user reads and carries the translation facts
needed to apply a following memory instruction. -/
structure ReadFrame (s t : State) : Prop where
  walks : Walks (seeReset s) (seeReset t)
  bytes : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs

theorem ReadFrame.trans {s t u : State} (h : ReadFrame s t) (k : ReadFrame t u) : ReadFrame s u := by
  refine ⟨h.walks.trans k.walks, fun q => ?_, fun i => (k.vec i).trans (h.vec i),
    extraKept_trans h.extra k.extra⟩
  rw [k.bytes, el0ReadByte_seeReset, h.bytes]
end CertiFFI.Card.Walk
end
