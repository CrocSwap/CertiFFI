/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.AllocReads

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical

variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

theorem slotEq (r : LaunchRecord) (a : IscRt) (req : t.regs.gpr[0] = 40#64) :
    (allocArgs r a t).slot = a.slot := by
  change a.heap + ((t.regs.gpr[0].setWidth 32 |>.setWidth 64) + 7#64 &&& 0x1fffffff8#64) + 280#64 = _
  rw [req]
  rfl

structure Geometry (a : IscRt) (e : IscE Scalar) : Prop where
  sp : 8256 ≤ e.sp0.toNat ∧ e.sp0.toNat ≤ 2^55
  tls : a.tls.toNat + 48 ≤ 2^55
  slot : a.slot.toNat + 8 ≤ 2^55
  page : a.pg.toNat + 32 ≤ 2^55
  block : a.blk.toNat + 40 ≤ 2^55
  st : Apart (e.sp0 - 8256#64,8256) (a.tls + 32#64,16)
  ss : Apart (e.sp0 - 8256#64,8256) (a.slot,8)
  spg : Apart (e.sp0 - 8256#64,8256) (a.pg + 8#64,24)
  sb : Apart (e.sp0 - 8256#64,8256) (a.blk,40)
  tp : Apart (a.tls + 32#64,8) (a.pg + 8#64,24)
  tb : Apart (a.tls + 32#64,8) (a.blk,40)
  bp : Apart (a.blk,40) (a.pg + 8#64,24)

theorem geometry (h : Warm a r e s) (tls : a.tls.toNat + 48 ≤ 2^55) :
    Geometry a e := by
  have pair := h.apart.1
  simp only [IscRt.stores,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at pair
  have sp := h.bound (e.sp0 - 8256#64,8256) (by simp [IscRt.stores,iscDepth])
  have pg := h.bound (a.pg,8) (by simp [IscRt.words])
  have page := h.bound (a.pg + 8#64,24) (by simp [IscRt.stores])
  have slot := h.bound (a.slot,8) (by simp [IscRt.words])
  have blk := h.bound (a.blk,40) (by simp [IscRt.stores])
  have ss := h.apart.2 (e.sp0 - 8256#64,8256) (by simp [IscRt.stores,iscDepth])
    (a.slot,8) (by simp [IscRt.words])
  have ht := h.apart.2 (e.sp0 - 8256#64,8256) (by simp [IscRt.stores,iscDepth])
    (a.tls + 40#64,8) (by simp [IscRt.words])
  have reserve : 8256 ≤ e.sp0.toNat := h.reserve
  obtain ⟨⟨st,sb,spg⟩,⟨tb,tp⟩,bp,_⟩ := pair
  refine ⟨⟨reserve,?_⟩,tls,slot,?_,blk,?_,ss,spg,sb,tp,tb,bp⟩
  · simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at sp
    omega
  · simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at page
    change a.pg.toNat + 8 ≤ 2^55 at pg
    omega
  · change Apart (e.sp0 - 8256#64,8256) (a.tls + 32#64,8) at st
    simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at ht st ⊢
    omega

theorem Geometry.placement (h : Geometry a e) (r : LaunchRecord)
    (req : t.regs.gpr[0] = 40#64) (sp : t.regs.SP_EL0 = e.sp0 - 64#64) :
    Placement (allocArgs r a t) := by
  have fp : (allocArgs r a t).fp = e.sp0 - 96#64 := by
    change t.regs.SP_EL0 - 32#64 = _
    rw [sp,BitVec.sub_sub]
    rfl
  obtain ⟨bound,tls,slot,page,blk,st,ss,spg,sb,tp,tb,_⟩ := h
  constructor <;> (try rw [fp]) <;> (try rw [slotEq r a req]) <;>
    simp only [Apart,BitVec.toNat_sub,BitVec.toNat_ofNat,allocArgs] at st ss spg sb tp tb ⊢ <;> omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
