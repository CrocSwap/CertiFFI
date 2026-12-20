/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Store
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs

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

open KitMem
variable {s : State} {a b x : VA} {n m : Nat}

/-- Per-byte injectivity gives exactly the narrower alias premise
needed at each actual scalar or pair store. -/
theorem aliasOfBytes (h : ∀ i < n, WriteNoAlias s (a + BitVec.ofNat 64 i) 1) :
    WriteNoAlias s a n := by
  have h0 (i : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 i := by simp
  refine ⟨?_,?_,?_⟩
  · intro q lo i hi p src dst
    obtain ⟨j,hj,tag⟩ := (h i hi).1 q lo 0 (by decide) p (by rwa [h0]) dst
    have : j = 0 := by omega
    subst j
    exact ⟨i,hi,by rwa [h0] at tag⟩
  · intro i hi p src
    exact (h i hi).2.1 0 (by decide) p (by rwa [h0])
  · intro q p lo src i hi
    simpa only [h0] using (h i hi).2.2 q p lo src 0 (by decide)

theorem exactOfTag (hx : Untagged x) (bound : a.toNat + n ≤ 2^55)
    (hit : InFoot a n x) : InFootX a n x := by
  obtain ⟨i,hi,eq⟩ := hit
  have lo : (a + BitVec.ofNat 64 i).toNat < 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact ⟨i,hi,by rwa [TagEq,tagLow hx,tagLow lo] at eq⟩

theorem missSpan (ha : a.toNat + n ≤ 2^55) (hb : b.toNat + m ≤ 2^55)
    (dis : Apart (a,n) (b,m)) (j : Nat) (hj : j < m) :
    ¬ InFootX a n (b + BitVec.ofNat 64 j) := by
  rintro ⟨i,hi,eq⟩
  have he := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at he
  simp only [Apart] at dis
  omega

theorem subspan {P : VA → Prop} (h : ∀ i < n, P (a + BitVec.ofNat 64 i))
    (off : Nat) (hb : off + m ≤ n) (eq : b = a + BitVec.ofNat 64 off) :
    ∀ j < m, P (b + BitVec.ofNat 64 j) := by
  intro j hj
  rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega)

theorem lowAdd (h : a.toNat + n ≤ 2^55) (i : Nat) (hi : i < n) :
    Untagged (a + BitVec.ofNat 64 i) := by
  unfold Untagged
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem tagMiss {W : VA → Prop} (bound : ∀ y, W y → Untagged y)
    (hx : Untagged x) (out : ¬ W x) : ¬ TagClosed W x := by
  rintro ⟨y,hy,eq⟩
  rw [TagEq,tagLow hx,tagLow (bound y hy)] at eq
  exact out (eq.symm ▸ hy)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
