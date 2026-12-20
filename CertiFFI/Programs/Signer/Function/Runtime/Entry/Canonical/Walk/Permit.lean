/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Grant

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
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

variable {xs ys : List RunStep}

theorem stackPermit {m : Main.Ent} (w : Warm a r e s) (sp : m.sp = e.sp0)
    {q : VA} (hit : m.foot q) : iscWrites r e a xs q := by
  have p := stackFoot (m := m) (by rw [sp];exact (geometry w w.low.1).sp) hit
  have lo := (geometry w w.low.1).sp
  rw [sp] at p
  left
  refine ⟨(q - (e.sp0 - 8256#64)).toNat,?_,?_⟩
  · simp only [iscDepth,BitVec.toNat_sub,BitVec.toNat_ofNat] at p ⊢
    omega
  · change q = e.sp0 - 8256#64 + _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

theorem allocPermit (sp : t.regs.SP_EL0 = e.sp0 - 64#64)
    {q : VA} (hit : (allocArgs r a t).foot q) : iscWrites r e a xs q := by
  obtain ⟨x,hx,v⟩ := hit
  simp only [Alloc.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left
    obtain ⟨i,hi,rfl⟩ := v
    exact ⟨8160 + i,by change i < 16 at hi;unfold iscDepth;omega,
      by rw [BitVec.ofNat_add,← BitVec.add_assoc]
         apply congrArg (· + BitVec.ofNat 64 i)
         simp only [Alloc.Ent.fp,allocArgs,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
         rfl⟩
  · left
    obtain ⟨i,hi,rfl⟩ := v
    exact ⟨8176 + i,by change i < 8 at hi;unfold iscDepth;omega,
      by rw [BitVec.ofNat_add,← BitVec.add_assoc]
         apply congrArg (· + BitVec.ofNat 64 i)
         simp only [Alloc.Ent.fp,allocArgs,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
         rfl⟩
  · exact .inr (.inl v)
  · exact .inr (.inr (.inr (.inl v)))
  · obtain ⟨i,hi,rfl⟩ := v
    exact .inr (.inr (.inl ⟨i,by change i < 8 at hi;omega,rfl⟩))
  · obtain ⟨i,hi,rfl⟩ := v
    refine .inr (.inr (.inl ⟨8 + i,by change i < 4 at hi;omega,?_⟩))
    rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc a.pg]; rfl
  · obtain ⟨i,hi,rfl⟩ := v
    refine .inr (.inr (.inr (.inl ⟨4 + i,by change i < 2 at hi;omega,?_⟩)))
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl

theorem afterGrant (g : gotBlock r a xs) {q : VA} (hit : reserve a e q) :
    iscWrites r e a (xs ++ ys) q := by
  obtain ⟨x,hx,v⟩ := hit
  simp only [IscRt.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact .inl v
  · exact .inr (.inl v)
  · obtain ⟨st,hst,h⟩ := g
    exact .inr (.inr (.inr (.inr ⟨⟨st,List.mem_append_left _ hst,h⟩,v⟩)))
  · exact .inr (.inr (.inl v))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
