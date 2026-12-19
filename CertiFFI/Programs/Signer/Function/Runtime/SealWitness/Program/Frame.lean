/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.BlockData

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem frame_region {s : State} (read : Readback s) (tables : Nat → Prop)
    (off size : Nat) (bound : off + size ≤ 432) :
    Region (input tables) s (BitVec.ofNat 64 (0x7000f000 + off)) size true := by
  refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
  intro i hi
  dsimp only
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  obtain ⟨m, hm, hw, _⟩ := read.perms (span_page frameSpan (i := off + i) (by omega))
  refine ⟨⟨frame, ?_, off + i, ?_, ?_⟩, m, hm, fun _ => hw⟩
  · change frame ∈ [frame]
    exact List.mem_cons_self
  · change off + i < (chunk 432 frameByte).length
    rw [chunk_length]; omega
  · rw [BitVec.ofNat_add]
    rfl

theorem ro_read {s : State} (read : Readback s) (j : Nat) (hi : j < Facts.load0Filesz) :
    userMem s (pointer j) = some (fileByte SignerImage.seg0 j) := by
  have pg : pageClass (page (pointer j)) = some (false,false) := by
    apply pageCheck_sound roCheck <;>
      simp only [pointer, BitVec.toNat_ofNat, bias, Facts.load0Vaddr, Facts.load0Filesz,
        Facts.load0Memsz] at * <;> omega
  rw [read.mem (mapped_of_page pg)]
  have h := ro_contents j hi
  rw [show Facts.load0Vaddr = 0 by decide, Nat.zero_add] at h
  rw [h]

theorem copy_ro {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) {start size : Nat} {f : Nat → BitVec 8}
    (span : Span start size f) (off file n : Nat) (dst : off + n ≤ size)
    (src : file + n ≤ Facts.load0Filesz)
    (values : ∀ i < n, f (off + i) = fileByte SignerImage.seg0 (file + i)) :
    SameBytes s (BitVec.ofNat 64 (start + off)) (addr r file) n := by
  intro i hi
  refine ⟨fileByte SignerImage.seg0 (file + i), ?_, ?_⟩
  · rw [← BitVec.ofNat_add, Nat.add_assoc, span_mem span read (by omega), values i hi]
  · rw [pointer_eq base, pointer, ← BitVec.ofNat_add, Nat.add_assoc]
    exact ro_read read _ (by omega)

theorem buffers {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) (tables : Nat → Prop) :
    Region (input tables) s (args 1) 64 true ∧
    SameBytes s (args 2) (addr r messageLo) 16 ∧
    SameBytes s (args 2+16) (addr r messageHi) 16 ∧
    SameBytes s (args 3) (addr r dataLo) 16 ∧
    SameBytes s (args 3+16) (addr r dataHi) 16 := by
  refine ⟨frame_region read tables 272 64 (by decide),
    copy_ro read base frameSpan 368 messageLo 16 (by decide) (by decide) ?_,
    copy_ro read base frameSpan 384 messageHi 16 (by decide) (by decide) ?_,
    copy_ro read base frameSpan 336 dataLo 16 (by decide) (by decide) ?_,
    copy_ro read base frameSpan 352 dataHi 16 (by decide) (by decide) ?_⟩ <;>
    intro i hi <;> unfold frameByte <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]

theorem callbacks {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) :
    SameBytes s (ctx.addr + 200) (addr r callback1) 32 := by
  intro i hi
  let j := callback1 - Facts.load2Vaddr + i
  have hj : j < Facts.load2Memsz := by unfold j callback1 Facts.load2Vaddr Facts.load2Memsz; omega
  refine ⟨relro j, ?_, ?_⟩
  · change userMem s (BitVec.ofNat 64 (0x20010000 + 200) + BitVec.ofNat 64 i) = _
    rw [← BitVec.ofNat_add, Nat.add_assoc, span_mem ctxSpan read (by omega)]
    unfold contextByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · have eq : addr r callback1 + BitVec.ofNat 64 i = pointer (Facts.load2Vaddr + j) := by
      rw [pointer_eq base, pointer, pointer, ← BitVec.ofNat_add]
      congr 1
      unfold j callback1 Facts.load2Vaddr
      omega
    rw [eq, read.mem (mapped_of_page (relro_page j hj)), relro_contents j hj]

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
