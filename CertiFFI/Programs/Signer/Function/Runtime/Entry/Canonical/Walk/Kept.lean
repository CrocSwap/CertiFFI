/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Spans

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

abbrev reserve (a : IscRt) (e : IscE Scalar) := Hit (a.stores e.sp0)

theorem reserveLow (w : Warm a r e s) : ∀ y, reserve a e y → Untagged y := by
  rintro _ ⟨x,hx,i,hi,rfl⟩
  exact lowAdd (w.bound x (by simp [hx])) i hi

theorem keepByte (w : Warm a r e s) {q : VA}
    (h : Hit (a.words r e.pa ++ iscKept r e) q) : ¬ TagClosed (reserve a e) q := by
  obtain ⟨y,hy,j,hj,rfl⟩ := h
  have low := w.bound y (by simp only [List.mem_append] at hy ⊢; exact hy.imp_left Or.inr)
  apply tagMiss (reserveLow w) (lowAdd low j hj)
  rintro ⟨x,hx,v⟩
  exact missSpan (w.bound x (by simp [hx])) low (w.apart.2 x hx y hy) j hj v

theorem rseq (w : Warm a r e s) (fr : OwnWritesView s t (TagClosed (reserve a e))) :
    RseqFrame r s t := by
  intro i hi
  have mem : (r.rseqArea + 8#64,12) ∈ iscKept r e := by simp [iscKept]
  exact fr _ (lowBit (lowAdd (w.bound _ (List.mem_append_right _ mem)) _ hi))
    (keepByte w ⟨_,List.mem_append_right _ mem,i,hi,rfl⟩)

theorem textKeep (w : Warm a r e s) {off : VA} {n : Nat}
    (lo : Facts.load1Vaddr ≤ off.toNat) (hi : off.toNat + n ≤ Facts.load1Vaddr + Facts.load1Filesz) :
    ∀ j < n, ¬ TagClosed (reserve a e) (r.base + off + BitVec.ofNat 64 j) := by
  apply subspan (P := fun q => ¬ TagClosed (reserve a e) q)
    (a := Seal.addr r Facts.load1Vaddr) (n := Facts.load1Filesz) _
    (off.toNat - Facts.load1Vaddr) (by omega)
  · change _ = r.base + BitVec.ofNat 64 Facts.load1Vaddr + _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · exact fun j hj => keepByte w ⟨(Seal.addr r Facts.load1Vaddr,Facts.load1Filesz),
      by simp [iscKept],j,hj,rfl⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
