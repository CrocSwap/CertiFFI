/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Bytes

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem pointer_eq {r : LaunchRecord} (base : r.base = BitVec.ofNat 64 bias) (i : Nat) :
    addr r i = pointer i := by
  unfold addr pointer
  rw [base, BitVec.ofNat_add]

theorem fileByte_eq {h : String} {size : Nat} (length : h.length = 2 * size)
    {i : Nat} (bound : i < size) : hexByteAt h i = some (fileByte h i) := by
  unfold fileByte hexByteAt
  rw [ite_eq_left (by omega)]
  rfl

theorem relative_ok_at (r : LaunchRecord) (base : r.base = BitVec.ofNat 64 bias) :
    relative.length = 8122 ∧ (relative.map Prod.fst).Nodup ∧
    (callback1,target1) ∈ relative ∧ (callback2,target2) ∈ relative ∧
    ∀ p ∈ relative, Facts.load2Vaddr ≤ p.1 ∧ p.1 % 8 = 0 ∧
      p.1 + 8 ≤ Facts.load2Vaddr + Facts.load2Memsz ∧ r.base.toNat + p.2 < 2^55 := by
  refine ⟨relative_ok.length, relative_ok.unique, relative_callback1, relative_callback2, ?_⟩
  rw [base]
  exact relative_ok.bounds

theorem relro_valid {g : Setup} (pairs : g.relative = relative) {r : LaunchRecord}
    (base : r.base = BitVec.ofNat 64 bias)
    (length : SignerImage.seg2.length = 2 * Facts.load2Filesz) (i : Nat) :
    Relocated g r i (relro i) := by
  unfold Relocated relro
  rw [pairs]
  dsimp only
  split
  · rename_i p h
    have hm := List.find?_some h
    have bounds : p.1 ≤ Facts.load2Vaddr + i ∧ Facts.load2Vaddr + i < p.1 + 8 :=
      of_decide_eq_true hm
    rw [h, pointer_eq base, le64, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rename_i h
    rw [h]
    split
    · rename_i hi
      exact fileByte_eq length hi
    · rfl

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
