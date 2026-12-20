/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.AllocInput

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

def Hit (xs : List Span) (q : VA) := ∃ x ∈ xs, InFootX x.1 x.2 q

theorem Hit.apply {xs : List Span} {q : VA} {P : VA → Prop} (h : Hit xs q)
    (f : ∀ x ∈ xs, ∀ i < x.2, P (x.1 + BitVec.ofNat 64 i)) : P q := by
  obtain ⟨x,hx,i,hi,rfl⟩ := h
  exact f x hx i hi

theorem Hit.left {xs ys : List Span} {q : VA} (h : Hit xs q) : Hit (xs ++ ys) q := by
  obtain ⟨x,hx,v⟩ := h
  exact ⟨x,List.mem_append_left _ hx,v⟩

theorem Hit.inside {xs : List Span} {q b d : VA} {n m : Nat} (h : InFootX b m q)
    (mem : (d,n) ∈ xs) (off : Nat) (le : off + m ≤ n) (eq : b = d + BitVec.ofNat 64 off) :
    Hit xs q := by
  obtain ⟨j,hj,rfl⟩ := h
  exact subspan (P := Hit xs) (fun i hi => ⟨(d,n),mem,i,hi,rfl⟩) off le eq j hj

theorem allocStores (sp : t.regs.SP_EL0 = e.sp0 - 64#64) {q : VA}
    (hit : (allocArgs r a t).foot q) : Hit (a.stores e.sp0) q := by
  obtain ⟨x,hx,v⟩ := hit
  simp only [Alloc.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine Hit.inside v (d := e.sp0 - 8256#64) (n := 8256) (by simp [IscRt.stores,iscDepth]) 8160 (by simp) ?_
    simp only [Alloc.Ent.fp,allocArgs,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · refine Hit.inside v (d := e.sp0 - 8256#64) (n := 8256) (by simp [IscRt.stores,iscDepth]) 8176 (by simp) ?_
    simp only [Alloc.Ent.fp,allocArgs,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · refine Hit.inside v (d := a.tls + 32#64) (n := 8) (by simp [IscRt.stores,iscDepth]) 0 (by simp) ?_
    simp [allocArgs]
  · refine Hit.inside v (d := a.blk) (n := 40) (by simp [IscRt.stores,iscDepth]) 0 (by simp) ?_
    simp [allocArgs]
  · refine Hit.inside v (d := a.pg + 8#64) (n := 24) (by simp [IscRt.stores,iscDepth]) 0 (by simp) ?_
    simp [allocArgs]
  · refine Hit.inside v (d := a.pg + 8#64) (n := 24) (by simp [IscRt.stores,iscDepth]) 8 (by simp) ?_
    rw [BitVec.add_assoc]; rfl
  · refine Hit.inside v (d := a.blk) (n := 40) (by simp [IscRt.stores,iscDepth]) 4 (by simp) ?_
    rfl

theorem allocLoads (sp : t.regs.SP_EL0 = e.sp0 - 64#64) (req : t.regs.gpr[0] = 40#64)
    {q : VA} (hit : Hit (allocArgs r a t).loads q) :
    Hit (a.stores e.sp0 ++ a.words r e.pa) q := by
  obtain ⟨x,hx,v⟩ := hit
  simp only [Alloc.Ent.loads,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨i,hi,rfl⟩ := v
    change i < 16 at hi
    by_cases lt : i < 8
    · exact ⟨(a.tls + 32#64,8),by simp [IscRt.stores],i,lt,rfl⟩
    · refine ⟨(a.tls + 40#64,8),by simp [IscRt.words],i-8,by change i-8<8;omega,?_⟩
      change a.tls + 32#64 + BitVec.ofNat 64 i = a.tls + 40#64 + BitVec.ofNat 64 (i-8)
      rw [show a.tls + 40#64 = a.tls + 32#64 + 8#64 by rw [BitVec.add_assoc];rfl,
        BitVec.add_assoc (a.tls + 32#64),← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]
  · simp only [slotEq r a req] at v
    exact ⟨(a.slot,8),by simp [IscRt.words],v⟩
  all_goals apply Hit.left; apply allocStores (r := r) sp
  all_goals exact ⟨_,by simp [Alloc.Ent.stores],v⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
