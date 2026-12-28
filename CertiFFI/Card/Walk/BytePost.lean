/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkBytePost
public import CertiFFI.Card.Walk.Write
public import CertiFFI.Card.Walk.Read
public import CertiFFI.Card.Walk.LoadPost
public import CertiFFI.Card.Walk.StorePost
public import CertiFFI.Card.Walk.Access
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.WritePair
/-! Table rows for the byte post-index pair: `ldrb Wt, [Xn|SP], #imm` and
`strb Wt, [Xn|SP], #imm`. The access is ONE byte at the row's base; the next
row has the base advanced by the offset (`SP` for register 31, else the GPR
file at `Rn`, written after `Rt` for the load). The writeback overlap
(`Rn = Rt ≠ 31`) is excluded by the `ov` argument. -/
open IsaWitness.Release.Export.KitL1 (onGpr)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.Walk.Table (alignedByte)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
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

open KitMem KitL1 Forms.LoadStore Site
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
open IsaWitness.Forms.Impl.LdstKit (loadVal)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
namespace Table
variable {a : Table} {s₀ s t : State} {i n : Nat} {b : BitVec 64}

/-- The line view of a load with base writeback from the row's byte view, at
the access address `b`. -/
theorem At.loadWbView (h : a.At s₀ i s) (next : a.Next i)
    {see : Int} {dsz : Nat} {rn : BitVec 5} {d : BitVec (dbytes dsz * 8)}
    (sp : a.StackOK i rn) (sz : Width (dbytes dsz))
    (read : a.ReadAt s₀ i b (dbytes dsz) d) (al : Mem.Store.isAligned b (dbytes dsz) = true) :
    LoadWbView s (a.word i) see dsz rn b d := by
  refine ⟨next.nr,formAvoidsOkPL_append_left next.cont.av,?_,h.cur.sep,
    by rw [h.sp]; exact sp,sz,h.bytes read,fun j hj => h.walk.normal (read.normal j hj),
    read.low,al⟩
  rintro u ⟨f,draw,reach⟩
  obtain ⟨_,_,_,B⟩ := h.cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach h.cur.bt

/-- `ldrb Wt, [Xn|SP], #imm`: the byte `d` at the base `b` is zero-extended
into `Rt`, then the base becomes `b + imm`. -/
theorem readBytePost (good : a.Valid) (next : a.Next i) (x : LdrbImmPost.Fields)
    (cf : classifyForm (a.word i) = some LdrbImmPost.form)
    (enc : LdrbImmPost.encode x = a.word i) (ov : LdrbImmPost.overlap x = false)
    {d : BitVec (dbytes 8 * 8)} (read : a.ReadAt s₀ i b (dbytes 8) d)
    (addr : a.base i x.Rn = b) (stack : a.StackOK i x.Rn)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : (if x.Rn.toNat = 31 then
        (a.gpr i).setIfInBounds x.Rt.toNat (loadVal 8 32 false (Sail.BitVec.castWidth d))
      else ((a.gpr i).setIfInBounds x.Rt.toNat
        (loadVal 8 32 false (Sail.BitVec.castWidth d))).setIfInBounds x.Rn.toNat
          (b + LdrbImmPost.offset x)) = a.gpr (i+1))
    (sp : (if x.Rn.toNat = 31 then b + LdrbImmPost.offset x else a.sp i) = a.sp (i+1))
    (v : a.view i = a.view (i+1)) (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq : baseVal x.Rn s.regs = b := (h.base x.Rn).trans addr
  obtain ⟨t,_,_,r⟩ := ldrbPost h.cur.ready x cf enc ov d
    (by rw [eq]; exact h.loadWbView next stack (by unfold Width; decide) read (alignedByte b))
  rw [eq] at r
  exact ⟨t,h.plain good next r.cycle r.extra r.vec r.frame (by rw [r.pc,h.pc,pc])
    (by rw [r.gpr,h.gpr,gp]) (by rw [r.sp,h.sp,sp]) v (test t)⟩

/-- `strb Wt, [Xn|SP], #imm`: the low byte of `Rt` at this row (zero for
register 31) is written at the base `b`, then the base becomes `b + imm`. -/
theorem writeBytePost (good : a.Valid) (next : a.Next i) (x : StrbImmPost.Fields)
    (cf : classifyForm (a.word i) = some StrbImmPost.form)
    (enc : StrbImmPost.encode x = a.word i) (ov : StrbImmPost.overlap x = false)
    (store : a.WriteAt s₀ b (dbytes 8))
    (addr : a.base i x.Rn = b) (stack : a.StackOK i x.Rn)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : (if x.Rn.toNat = 31 then a.gpr i
      else (a.gpr i).setIfInBounds x.Rn.toNat (b + StrbImmPost.offset x)) = a.gpr (i+1))
    (sp : (if x.Rn.toNat = 31 then b + StrbImmPost.offset x else a.sp i) = a.sp (i+1))
    (view : a.updated i b (dbytes 8)
      (Sail.BitVec.castWidth (storeData 8 x.Rt (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq : baseVal x.Rn s.regs = b := (h.base x.Rn).trans addr
  obtain ⟨t,_,_,r⟩ := strbPost h.cur.ready x cf enc ov
    (h.writeGuard next eq stack (by unfold Width; decide) store.access (alignedByte b))
  rw [eq,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.extra r.vec r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (by rw [r.gpr,h.gpr,gp]) (by rw [r.sp,h.sp,sp]) view (test t)⟩

end Table
end CertiFFI.Card.Walk
end
