/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Backing
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Image
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Width0From0
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Width1From0
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Width2From0

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem file_read {a : Input} {s : State} {r : LaunchRecord} (h : Backing a s)
    (base : r.base = BitVec.ofNat 64 bias) {off size : Nat} {data : String} {exec : Bool}
    (span : bias + off + size ≤ 2^55) (length : data.length = 2 * size)
    (checks : pageCheck (bias + off) size false exec = true)
    (contents : ∀ j < size, virtualByte (pointer (off + j)) = fileByte data j) :
    FileAt a r s off size data exec := by
  have hb : r.base.toNat = bias := by rw [base]; rfl
  refine ⟨?_, by rwa [hb], ?_⟩
  · rw [pointer_eq base, pointer, BitVec.toNat_ofNat, hb, Nat.mod_eq_of_lt (by omega)]
  intro j hj
  rw [pointer_eq base]
  have pos : (pointer (off + j)).toNat = bias + (off + j) := by
    rw [pointer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have pg := pageCheck_sound checks (v := pointer (off+j)) (by omega) (by omega)
  exact ⟨_, fileByte_eq length hj, (contents j hj) ▸ h.byte (mapped_of_page pg), h.reads.perms pg⟩

theorem ro_contents (j : Nat) (hj : j < Facts.load0Filesz) :
    virtualByte (pointer (Facts.load0Vaddr + j)) = fileByte SignerImage.seg0 j := by
  have pos : (pointer (Facts.load0Vaddr + j)).toNat = bias + j := by
    unfold Facts.load0Filesz at hj
    unfold pointer bias Facts.load0Vaddr
    rw [BitVec.toNat_ofNat]; omega
  unfold virtualByte
  dsimp only
  rw [pos, Nat.add_sub_cancel_left, ite_eq_right (by omega), ite_eq_left hj]

theorem text_contents (j : Nat) (hj : j < Facts.load1Filesz) :
    virtualByte (pointer (Facts.load1Vaddr + j)) = fileByte SignerImage.seg1 j := by
  have pos : (pointer (Facts.load1Vaddr + j)).toNat = bias + (Facts.load1Vaddr + j) := by
    unfold Facts.load1Filesz at hj
    unfold pointer bias Facts.load1Vaddr
    rw [BitVec.toNat_ofNat]; omega
  have sep : Facts.load0Filesz ≤ Facts.load1Vaddr := by decide
  unfold virtualByte
  dsimp only
  rw [pos, Nat.add_sub_cancel_left, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem relro_contents (j : Nat) (hj : j < Facts.load2Memsz) :
    virtualByte (pointer (Facts.load2Vaddr + j)) = relro j := by
  have pos : (pointer (Facts.load2Vaddr + j)).toNat = bias + (Facts.load2Vaddr + j) := by
    unfold Facts.load2Memsz at hj
    unfold pointer bias Facts.load2Vaddr
    rw [BitVec.toNat_ofNat]; omega
  have sep : Facts.load0Filesz ≤ Facts.load2Vaddr ∧
      Facts.load1Vaddr + Facts.load1Filesz ≤ Facts.load2Vaddr := by decide
  unfold virtualByte
  dsimp only
  rw [pos, Nat.add_sub_cancel_left, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem readOnly {a : Input} {s : State} {r : LaunchRecord} (h : Backing a s)
    (base : r.base = BitVec.ofNat 64 bias) :
    FileAt a r s Facts.load0Vaddr Facts.load0Filesz SignerImage.seg0 false :=
  file_read h base (by decide) width0From0 roCheck ro_contents

theorem text {a : Input} {s : State} {r : LaunchRecord} (h : Backing a s)
    (base : r.base = BitVec.ofNat 64 bias) :
    FileAt a r s Facts.load1Vaddr Facts.load1Filesz SignerImage.seg1 true :=
  file_read h base (by decide) width1From0 textCheck text_contents

theorem relro_page (j : Nat) (hj : j < Facts.load2Memsz) :
    pageClass (page (pointer (Facts.load2Vaddr + j))) = some (false,false) := by
  apply pageCheck_sound relroCheck <;>
    simp only [pointer, BitVec.toNat_ofNat, bias, Facts.load2Vaddr, Facts.load2Memsz] at * <;> omega

theorem relocated {a : Input} {s : State} {r : LaunchRecord} (h : Backing a s)
    (base : r.base = BitVec.ofNat 64 bias) (i : Nat) (hi : i < Facts.load2Memsz) :
    byteAt a s (addr r (Facts.load2Vaddr + i)) (relro i) := by
  rw [pointer_eq base, ← relro_contents i hi]
  exact h.byte (mapped_of_page (relro_page i hi))

theorem protectedRelro {g : Setup} {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) (pairs : g.relative = relative)
    (i : Nat) (hi : i < Facts.load2Memsz) :
    Relocated g r i (relro i) ∧ ∃ m, userMap s (addr r (Facts.load2Vaddr + i)) = some m ∧
      m.perms.write = false ∧ m.perms.exec = false := by
  obtain ⟨m, hm, hw, hx, _⟩ := read.perms (relro_page i hi)
  rw [pointer_eq base]
  exact ⟨relro_valid pairs base width2From0 i, m, hm, hw, hx⟩

theorem slot {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) :
    WordAt s (addr r Facts.dataSlot) (addr r Facts.dataSlot.value) := by
  rw [pointer_eq base, pointer_eq base]
  apply read.word
  intro i hi
  dsimp only
  have pos : (pointer Facts.dataSlot + BitVec.ofNat 64 i).toNat = bias + Facts.dataSlot + i := by
    unfold pointer bias Facts.dataSlot
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨mapped_of_page (pageCheck_sound slotCheck (by omega) (by omega)), ?_⟩
  have limits : Facts.load0Filesz ≤ Facts.dataSlot ∧
      Facts.load1Vaddr + Facts.load1Filesz ≤ Facts.dataSlot ∧
      Facts.load2Vaddr + Facts.load2Memsz ≤ Facts.dataSlot ∧
      bias + Facts.dataSlot + 8 < 0x20000000 := by decide
  unfold virtualByte globalByte
  dsimp only
  rw [pos, Nat.add_assoc, Nat.add_sub_cancel_left, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
