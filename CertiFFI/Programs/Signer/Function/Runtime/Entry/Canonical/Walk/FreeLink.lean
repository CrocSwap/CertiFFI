/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.FreeData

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

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

theorem freeSpan (j : Fin FreeObj.fastLen) :
    (∃ i < Facts.freeObjectFnSize,
      FreeObj.pcOf (FreeObj.idx j.val) = FreeObj.foEntry + BitVec.ofNat 64 i) ∨
    (∃ i < Facts.miFreeSize,
      FreeObj.pcOf (FreeObj.idx j.val) = FreeObj.mfEntry + BitVec.ofNat 64 i) := by
  have h : ∀ k : Fin FreeObj.fastLen, if FreeObj.idx k.val < 100 then
      4 * FreeObj.idx k.val < Facts.freeObjectFnSize else
      4 * (FreeObj.idx k.val - 100) < Facts.miFreeSize := by decide +kernel
  have bound := h j
  unfold FreeObj.pcOf
  split <;> rename_i he <;> simp only [he, ite_true, ite_false] at bound
  · exact .inl ⟨_,bound,rfl⟩
  · exact .inr ⟨_,bound,rfl⟩

theorem freeOutside (xi : XI r e k s) :
    ¬ Callees.freeRegion (freeArgs r a f) e.ret := by
  rintro ⟨j,hj,eq⟩
  rcases freeSpan ⟨j,hj⟩ with ⟨i,hi,off⟩|⟨i,hi,off⟩
  · apply xi.outside (Seal.addr r Facts.freeObjectFnOff,Facts.freeObjectFnSize)
      (by simp [iscCallees]) i hi
    rw [eq]; exact (congrArg (r.base + ·) off).trans (BitVec.add_assoc _ _ _).symm
  · apply xi.outside (Seal.addr r Facts.miFreeOff,Facts.miFreeSize)
      (by simp [iscCallees]) i hi
    rw [eq]; exact (congrArg (r.base + ·) off).trans (BitVec.add_assoc _ _ _).symm

theorem freeLink (w : Warm a r e s) (c : AtFree xi a y f) :
    Callees.freeLink (freeArgs r a f) := by
  have lr : (freeArgs r a f).g0[30] = r.base + isCanonicalOff + 168#64 := c.lr
  have al := xi.entry.1.align
  have lo := xi.entry.1.boundBase
  unfold Callees.freeLink
  rw [lr]
  refine ⟨?_,?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · rintro ⟨j,hj,eq⟩
    have all : ∀ i : Fin FreeObj.fastLen, isCanonicalOff + 168#64 ≠
        FreeObj.pcOf (FreeObj.idx i.val) := by decide +kernel
    apply all ⟨j,hj⟩
    change _ = r.base + _ at eq
    rw [BitVec.add_assoc,BitVec.add_comm r.base,BitVec.add_comm r.base] at eq
    have he := congrArg (fun x => x - r.base) eq
    simpa only [BitVec.add_sub_cancel] using he
  · intro j hj hit
    have safe := textKeep w (off := isCanonicalOff) (n := 228) (by decide) (by decide)
      (168+j) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at safe
    exact safe ⟨_,freeStores c.obj hit,rfl⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
