/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRow

/-! Read permissions for both fields and the flag of each selected row. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Linux IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State}

open EC

theorem pointScope {p : BitVec 64}
    (place : p = L.rodataBase + BitVec.ofNat 64 (L.gTableOff + 72))
    (i : Nat) (hi : i < 15 * 72) : ctRodataScope L (p + BitVec.ofNat 64 i) := by
  rw [place,BitVec.add_assoc,← BitVec.ofNat_add]
  have := L.gTable_in
  exact ⟨_,by omega,rfl⟩

theorem pointTable (x : CtSignX L a img F sk msg nd r k s)
    {p : BitVec 64} (place : p = L.rodataBase + BitVec.ofNat 64 (L.gTableOff + 72))
    (align : p.toNat % 8 = 0) (mem : BitVec 64 → BitVec 8)
    (loaded : ∀ i, i < L.rodataLen → img.rodataByte i = mem (L.rodataBase + BitVec.ofNat 64 i))
    (rows : ∀ i, i < 15 → rowAt mem (p + BitVec.ofNat 64 (72 * i)) (ctGTableGeVal (i + 1))) :
    TableData s p := by
  have lo := x.system.disjoint.low_half _ (.inr (.inl (pointScope place 0 (by decide))))
  simp at lo
  have small (i n : Nat) (fit : i + n ≤ 15 * 72) :
      (p + BitVec.ofNat 64 i).toNat + n ≤ 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega)]
    omega
  have alg (i : Nat) (fit : i < 15 * 72) (div : i % 8 = 0) :
      Mem.Store.isAligned (p + BitVec.ofNat 64 i) 8 = true := by
    unfold Mem.Store.isAligned
    rw [beq_iff_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i hi
    apply rows i hi
    intro j hj
    have := L.gTable_in
    rw [BitVec.add_assoc,← BitVec.ofNat_add,place,BitVec.add_assoc,← BitVec.ofNat_add,
      x.user.rodataBytes _ (by omega),loaded _ (by omega)]
  · intro i hi
    refine ⟨?_,?_⟩
    · exact small _ _ (by omega)
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    refine ⟨?_,alg _ (by omega) (by omega),?_⟩
    · intro t ht
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact x.normal (.inl (pointScope place _ (by omega)))
    · exact small _ _ (by omega)
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact alg (72 * i + 64) (by omega) (by omega)
  · intro i hi j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
    exact x.normal (.inl (pointScope place _ (by omega)))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
