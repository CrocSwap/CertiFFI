/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Backing
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Image

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

/-- Concrete eight-byte checks are independent of physical state. -/
def wordCheck (p w : VA) : Bool :=
  (List.range 8).all fun i =>
    let v := p + BitVec.ofNat 64 i
    (pageClass (page v)).isSome && virtualByte v == octet w i

theorem wordCheck_sound {s : State} (read : Readback s) {p w : VA}
    (ok : wordCheck p w = true) : WordAt s p w := by
  apply read.word
  intro i hi
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,eq_of_beq h.2⟩

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
