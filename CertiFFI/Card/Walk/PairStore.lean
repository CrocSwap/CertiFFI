/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Write
open IsaWitness.Release.Export.KitL1 (onGpr)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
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

open Forms.LoadStore KitMem KitL1
open IsaWitness.Forms.Impl.LdstKit (storeData)
namespace Table
variable {a : Table} {s₀ : State} {i : Nat} {b : BitVec 64}

def HalfAccess (s₀ : State) (b : BitVec 64) : Prop :=
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (b + BitVec.ofNat 64 i)) ∧ Mem.Store.isAligned b 8 = true

theorem storePairX (good : a.Valid) (next : a.Next i) (x : StpOffset.Fields)
    (cf : classifyForm (a.word i) = some StpOffset.form)
    (enc : StpOffset.encode x = a.word i) (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (store : a.WriteAt s₀ b 16) (addr : a.base i x.Rn + StpOffset.offset x = b)
    (stack : a.StackOK i x.Rn) (al : Mem.Store.isAligned b 16 = true ∨ HalfAccess s₀ b)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1))
    (view : a.updated i b 16 (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (onGpr (a.gpr i)))
      (storeData 64 x.Rt2 (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq : pairVa x s = b := by unfold pairVa; rw [h.base,addr]
  have step : ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) 16
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) := by
    rcases al with full | ⟨norm,half⟩
    · exact stpOff h.cur.ready x cf enc sf ov
        (h.writeGuard next eq stack (.inr (.inr (.inr (.inr rfl)))) store.access full)
    · have wr := store.access.carry h.walk
      refine stpOffHalf h.cur.ready x cf enc sf ov ?_
      rw [eq]
      exact ⟨next.nr,formAvoidsOkPL_append_left next.cont.av,h.cur.bt,h.cur.small,h.cur.sep,
        wr.alias,by rw [h.sp]; exact stack,wr.wr,fun j hj => h.walk.normal (norm j hj),half,wr.low⟩
  obtain ⟨t,_,_,r⟩ := step
  rw [eq,h.data,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.extra r.vec r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.sp.trans (h.sp.trans sp))
    view (test t)⟩

theorem storePairW (good : a.Valid) (next : a.Next i) (x : StpOffset.Fields)
    (cf : classifyForm (a.word i) = some StpOffset.form)
    (enc : StpOffset.encode x = a.word i) (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (store : a.WriteAt s₀ b 8) (addr : a.base i x.Rn + StpOffset.offset x = b)
    (stack : a.StackOK i x.Rn) (al : Mem.Store.isAligned b 8 = true)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1))
    (view : a.updated i b 8 (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt (onGpr (a.gpr i)))
      (storeData 32 x.Rt2 (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq : pairVa x s = b := by unfold pairVa; rw [h.base,addr]
  obtain ⟨t,_,_,r⟩ := stpOffW h.cur.ready x cf enc sf ov
    (h.writeGuard next eq stack (.inr (.inr (.inr (.inl rfl)))) store.access al)
  rw [eq,h.data,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.extra r.vec r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.sp.trans (h.sp.trans sp))
    view (test t)⟩

end Table
end CertiFFI.Card.Walk
end
