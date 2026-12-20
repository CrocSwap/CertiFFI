/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.ComparatorText
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem comparatorBytes (i : Nat) (hi : i < codeBytes.length) :
    virtualByte (addr record Facts.lessThanBitOff + BitVec.ofNat 64 i) = codeBytes[i] := by
  have get : codeBytes[i] = codeBytes.getD i 0 := by
    simp [List.getD,List.getElem?_eq_getElem hi]
  rw [get]
  have bound : i < 140 := by rw [codeBytes_length] at hi; exact hi
  by_cases lo : i < 64
  · have chk : ∀ j : Fin 64, bytes_comparator0 j.val = codeBytes.getD j.val 0 := by decide +kernel
    exact (virtual_comparator0 i lo).trans (chk ⟨i,lo⟩)
  by_cases mid : i < 128
  · have chk : ∀ j : Fin 64, bytes_comparator64 j.val = codeBytes.getD (64+j.val) 0 := by decide +kernel
    obtain ⟨j,eq⟩ : ∃ j, i = 64 + j := ⟨i-64,by omega⟩
    subst i
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact (virtual_comparator64 j (by omega)).trans (chk ⟨j,by omega⟩)
  · have chk : ∀ j : Fin 12, bytes_comparator128 j.val = codeBytes.getD (128+j.val) 0 := by decide +kernel
    obtain ⟨j,eq⟩ : ∃ j, i = 128 + j := ⟨i-128,by omega⟩
    subst i
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact (virtual_comparator128 j (by omega)).trans (chk ⟨j,by omega⟩)

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
