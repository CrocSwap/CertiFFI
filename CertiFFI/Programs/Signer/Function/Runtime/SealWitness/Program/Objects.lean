/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.BlockRanges
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Frame
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.ScalarHeader

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem scalarOctet (i : Nat) (hi : i < 8) : scalarByte i = bytes_scalarHead i :=
  scalarHead i hi

theorem headerRead {s : State} (read : Readback s) (i : Nat) (hi : i < 8) :
    userMem s (scalar.start + BitVec.ofNat 64 i) = some (bytes_scalarHead i) := by
  change userMem s (BitVec.ofNat 64 (bias + Facts.dataSlot.value) + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  have h : Facts.dataSlot.value + i < Facts.load0Filesz := by
    unfold Facts.dataSlot.value Facts.load0Filesz; omega
  exact (ro_read read _ h).trans (congrArg some (scalarOctet i hi))

theorem persistent {s : State} (read : Readback s) :
    readLE (userMem s) scalar.start 4 = some 0 := by
  have a : userMem s scalar.start = some 0 := headerRead read 0 (by decide)
  have b : userMem s (scalar.start+1#64) = some 0 := headerRead read 1 (by decide)
  have c : userMem s (scalar.start+1#64+1#64) = some 0 := headerRead read 2 (by decide)
  have d : userMem s (scalar.start+1#64+1#64+1#64) = some 0 := headerRead read 3 (by decide)
  rw [readLE, a, readLE, b, readLE, c, readLE, d]
  rfl

theorem objects {s : State} (read : Readback s) (tables : Nat → Prop) :
    ∀ o ∈ (setup tables).objects, o.header.length = 8 ∧ o.start.toNat % 8 = 0 ∧
    o.header[6]? = some (BitVec.ofNat 8 o.slots.length) ∧ o.slots.length < 256 ∧
    (∃ tag, o.header[7]? = some tag ∧ tag.toNat ≤ 243) ∧
    (readLE (userMem s) o.start 4 = some 0 ↔ o.persistent = true) ∧
    ∀ v ∈ o.slots, ∃ t ∈ (setup tables).objects, t.start = v := by
  intro o ho
  obtain rfl := List.mem_singleton.mp (show o ∈ [scalar] from ho)
  refine ⟨chunk_length 8 scalarByte, by decide, ?_, by decide, ⟨0,?_,by decide⟩,
    ⟨fun _ => rfl, fun _ => persistent read⟩, ?_⟩
  · exact (chunk_get (n := 8) (i := 6) scalarByte (by decide)).trans
      (congrArg some (scalarOctet 6 (by decide)))
  · exact (chunk_get (n := 8) (i := 7) scalarByte (by decide)).trans
      (congrArg some (scalarOctet 7 (by decide)))
  · simp only [scalar, List.not_mem_nil, false_implies, implies_true]

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
