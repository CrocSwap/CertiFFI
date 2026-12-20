/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Endpoint

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness OSWitness.Machine
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
set_option autoImplicit false

/-- Only the initial image below the heap is needed for instruction fetch. -/
def ImageIntact (m : Bytes) : Prop :=
  ∀ v : VA, v.toNat < 0x20000000 → m v = virtualByte v

theorem ImageIntact.initial : ImageIntact virtualByte := fun _ _ => rfl

theorem ImageIntact.patchAbove {m : Bytes} {v : VA} {n : Nat} {d : BitVec (n*8)}
    (h : ImageIntact m) (hi : 0x20000000 ≤ v.toNat) : ImageIntact (patch m v n d) := by
  intro q hq
  rw [patch,ite_eq_right (by omega)]
  exact h q hq

theorem ImageIntact.code {m : Bytes} (h : ImageIntact m) :
    ∀ i < 140, let q := goalPC + BitVec.ofNat 64 i
               m q = virtualByte q := by
  intro i hi
  apply h
  have bound : goalPC.toNat + 140 < 0x20000000 := by decide +kernel
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
