/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Access
public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Walk.LdpPost
public import CertiFFI.Card.Walk.RegOffset
open IsaWitness.Release.Export.KitL1 (rd64G)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left pair16)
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
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
namespace Table
variable {a : Table} {s₀ s : State} {i : Nat} {b : BitVec 64}

theorem At.offset (h : a.At s₀ i s) (n : BitVec 5) (ext : ExtendType) (sh : Nat) :
    regOff n ext sh (seeReset s).regs =
      IsaWitness.Std.Forms.AddSubExtend.regValue ext sh (rd64G n (a.gpr i)) := by
  unfold regOff IsaWitness.Std.Forms.AddSubShift.rd64
  have hg : (seeReset s).regs.gpr = a.gpr i := h.gpr
  rw [hg]
  rfl

theorem At.pair (h : a.At s₀ i s) {lo hi : BitVec 64}
    (read : a.ReadAt s₀ i b 16 (pair16 lo hi)) :
    LineCert.LdpView b lo hi (seeReset s) :=
  ⟨h.cur.sep,h.bytes read,fun j hj => h.walk.normal (read.normal j hj),read.low⟩

theorem readPair (good : a.Valid) (n : a.Next i) (x : LdpOffset.Fields)
    (cf : classifyForm (a.word i) = some LdpOffset.form)
    (enc : LdpOffset.encode x = a.word i) (sf : x.sf = 1#1)
    (ov : LdpOffset.ovLDP x = false) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    {lo hi : BitVec 64} (read : a.ReadAt s₀ i b 16 (pair16 lo hi))
    (addr : a.base i x.Rn + LdpOffset.offset x = b) (stack : a.StackOK i x.Rn)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : ((a.gpr i).setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r⟩ := pairOff (x := x) (lo := lo) (hi := hi) h.cur.ready
    ⟨cf,enc,sf,ov,rt,rt2,n.nr,formAvoidsOkPL_append_left n.cont.av,h.cur.bt,
      by rw [h.sp]; exact stack, by rw [h.base,addr]; exact h.pair read⟩
  exact ⟨t,h.plain good n r.cycle r.extra r.vec r.frame (by rw [r.pc,h.pc,pc])
    (by rw [r.gpr,h.gpr,gp]) (r.sp.trans (h.sp.trans sp)) v (test t)⟩

theorem popPair (good : a.Valid) (n : a.Next i) (x : LdpPost.Fields)
    (cf : classifyForm (a.word i) = some LdpPost.form)
    (enc : LdpPost.encode x = a.word i) (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false)
    (ov : LdpPost.ovLDP x = false) (rn : x.Rn = 31#5)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    {lo hi : BitVec 64} (read : a.ReadAt s₀ i b 16 (pair16 lo hi))
    (addr : a.sp i = b) (stack : a.StackOK i x.Rn)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : ((a.gpr i).setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi = a.gpr (i+1))
    (sp : a.sp i + LdpPost.offset x = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r⟩ := ldpPost (x := x) (lo := lo) (hi := hi) h.cur.ready
    ⟨cf,enc,sf,wb,ov,rn,rt,rt2,n.nr,formAvoidsOkPL_append_left n.cont.av,h.cur.bt,h.cur.small,
      by rw [h.sp]; exact stack (by rw [rn]; rfl), by rw [h.sp,addr]; exact h.pair read⟩
  exact ⟨t,h.plain good n r.cycle r.extra r.vec r.frame (by rw [r.pc,h.pc,pc])
    (by rw [r.gpr,h.gpr,gp]) (by rw [r.sp,h.sp,sp]) v (test t)⟩

theorem readScalar (good : a.Valid) (n : a.Next i) (x : LdrImmU.Fields)
    (cf : classifyForm (a.word i) = some LdrImmU.form)
    (enc : LdrImmU.encode x = a.word i) (rt : x.Rt.toNat ≠ 31)
    {d : BitVec (dbytes (LdrImmU.dsz x) * 8)}
    (read : a.ReadAt s₀ i b (dbytes (LdrImmU.dsz x)) d)
    (addr : a.base i x.Rn + LdrImmU.offset x = b)
    (stack : a.StackOK i x.Rn) (sz : Width (dbytes (LdrImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (LdrImmU.dsz x)) = true)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : (a.gpr i).setIfInBounds x.Rt.toNat
      (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d)) = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r⟩ := ldr h.cur.ready x cf enc rt d
    (h.loadView n addr stack sz read al)
  exact ⟨t,h.load good n r pc gp sp v (test t)⟩

theorem readIndexed (good : a.Valid) (n : a.Next i) (x : LdrReg.Fields)
    (cf : classifyForm (a.word i) = some LdrReg.form)
    (enc : LdrReg.encode x = a.word i) (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rt : x.Rt.toNat ≠ 31) (rm : x.Rm.toNat ≠ 31)
    {d : BitVec (dbytes (LdrReg.dsz x) * 8)}
    (read : a.ReadAt s₀ i b (dbytes (LdrReg.dsz x)) d)
    (addr : a.base i x.Rn + IsaWitness.Std.Forms.AddSubExtend.regValue
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrReg.shiftOf x)
      (rd64G x.Rm (a.gpr i)) = b)
    (stack : a.StackOK i x.Rn) (sz : Width (dbytes (LdrReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (LdrReg.dsz x)) = true)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : (a.gpr i).setIfInBounds x.Rt.toNat
      (loadVal (LdrReg.dsz x) (LdrReg.regsz x) false (Sail.BitVec.castWidth d)) = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r⟩ := ldrReg h.cur.ready x cf enc opt rn rt rm d h.cur.bt
    (h.loadView n (by rw [h.offset]; exact addr) stack sz read al)
  exact ⟨t,h.load good n r.toLoad pc gp sp v (test t)⟩

end Table
end CertiFFI.Card.Walk
end
