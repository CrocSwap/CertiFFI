/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Install
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindIscText
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindComparatorText
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindObjectText
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Text
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static5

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

open CertiFFI.Programs.Signer.Function.Card.LessThanBit (words codeBytes)
variable {k : LinuxK}

def targets (r : LaunchRecord) : Text := fun p v =>
  (p = r.base + allocOff ∧ v = Alloc.warmWord 0) ∨
  (p = r.base + ltbOff ∧ v = words 0) ∨
  (p = r.base + freeOff ∧ v = FreeObj.foWord 0)

theorem offsetLow (image : ImageAt r s) {off : VA}
    (hi : off.toNat + 4 ≤ Facts.load2Vaddr + Facts.load2Memsz) :
    (r.base + off).toNat + 4 ≤ 2^55 := by
  have := image.bound
  rw [BitVec.toNat_add];omega

theorem targetLow (image : ImageAt r s) :
    ∀ p v, targets r p v → ∀ j < 4, (p + BitVec.ofNat 64 j).getLsbD 55 = false := by
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) j hj <;>
    exact lowBit (lowAdd (offsetLow image (by decide)) j hj)

theorem targetWord {n : Nat} {f : Nat → BitVec 8} {off : VA} {b : BitVec 32}
    (image : ImageAt r s) (code : Step.CodeImg (seeReset s) (r.base + off) n f)
    (sz : 4 ≤ n) (al : off.toNat % 4 = 0)
    (bytes : ∀ j : Fin 4, f j.val = b.extractLsb' (8 * j.val) 8)
    (st : LineCert.WordStatic b) :
    FetchAt s (r.base + off) b := by
  refine ⟨?_,st,fun i => b.extractLsb' (8 * i) 8,?_,assemble _⟩
  · have := image.aligned
    rw [BitVec.toNat_add]
    omega
  · intro i hi
    have h := code i (by omega)
    rw [show f i = _ from bytes ⟨i,hi⟩] at h
    exact h

theorem targetFetch (image : ImageAt r s) : ∀ p v, targets r p v → FetchAt s p v := by
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact targetWord image (warmImage image) (by decide) (by decide) (by decide +kernel)
      (Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel))
  · exact targetWord image (ltbImage image) (by decide) (by decide) (by decide +kernel)
      (Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel))
  · exact targetWord image (objImage image) (by decide) (by decide) (by decide +kernel)
      (Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel))

def caller (xi : XI r e k s) : Context :=
  context xi.entry r.main k (targets r) (targetLow xi.image)

theorem safeCaller (xi : XI r e k s) (w : Warm a r e s) : SafeText (caller xi) (reserve a e) := by
  rintro _ _ (⟨j,hj,_,rfl,rfl⟩ | h) i hi
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact textKeep w (off := isCanonicalOff) (n := 228) (by decide) (by decide) _ (by omega)
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact textKeep w (n := 4) (by decide) (by decide) i hi

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
