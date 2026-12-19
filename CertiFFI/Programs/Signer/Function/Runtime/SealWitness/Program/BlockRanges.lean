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

theorem scalar_bytes : scalar.block.bytes = chunk 40 scalarByte := by
  change chunk 8 scalarByte ++ [] ++ chunk 32 (fun i => scalarByte (8 + i)) =
    chunk (8 + 32) scalarByte
  unfold chunk
  rw [List.append_nil, List.range_add, List.map_append, List.map_map]
  rfl

theorem scalar_block {a : Input} {s : State} (h : Backing a s) : BlockAt a s scalar.block := by
  have len : scalar.block.bytes.length = 40 := by rw [scalar_bytes, chunk_length]
  refine ⟨?_, by rw [len]; decide, ?_, by simp [ObjectLayout.block, scalar]⟩
  · intro e
    rw [e] at len
    contradiction
  · intro i v hv
    have hi := (List.getElem?_eq_some_iff.mp hv).choose
    rw [len] at hi
    rw [scalar_bytes, chunk_get _ hi] at hv
    cases Option.some.inj hv
    have bound : Facts.dataSlot.value + i < Facts.load0Filesz := by
      unfold Facts.dataSlot.value Facts.load0Filesz; omega
    have pg : pageClass (page (pointer (Facts.dataSlot.value + i))) = some (false,false) := by
      apply pageCheck_sound roCheck <;>
        simp only [pointer, BitVec.toNat_ofNat, bias, Facts.load0Vaddr, Facts.load0Filesz,
          Facts.load0Memsz, Facts.dataSlot.value] at * <;> omega
    have eq := ro_contents _ bound
    rw [show Facts.load0Vaddr = 0 by decide, Nat.zero_add] at eq
    change byteAt a s (BitVec.ofNat 64 (bias + Facts.dataSlot.value) + BitVec.ofNat 64 i)
      (fileByte SignerImage.seg0 (Facts.dataSlot.value + i))
    rw [← BitVec.ofNat_add, Nat.add_assoc, ← eq]
    exact h.byte (mapped_of_page pg)

theorem bytes_eq (tables : Nat → Prop) :
    bytes (input tables) = [frame, ctx, scalar.block, tlsBlock] := rfl

theorem blocks {s : State} {tables : Nat → Prop} (back : Backing (input tables) s) :
    ∀ b ∈ bytes (input tables), BlockAt (input tables) s b := by
  rw [bytes_eq]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact span_block frameSpan (by decide) back
  · exact span_block ctxSpan (by decide) back
  · exact scalar_block back
  · exact span_block tlsSpan (by decide) back

theorem interval {b : Block} {v : VA} {start size : Nat}
    (addrEq : b.addr.toNat = start) (len : b.bytes.length = size)
    (bound : start + size ≤ 2^55) (hv : Within b v) :
    start ≤ v.toNat ∧ v.toNat < start + size := by
  obtain ⟨i,hi,rfl⟩ := hv
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem frame_interval {v : VA} (h : Within frame v) :
    0x7000f000 ≤ v.toNat ∧ v.toNat < 0x7000f000 + 432 := by
  apply interval rfl _ (by decide) h
  simp only [frame, chunk_length]

theorem ctx_interval {v : VA} (h : Within ctx v) :
    0x20010000 ≤ v.toNat ∧ v.toNat < 0x20010000 + 240 := by
  apply interval rfl _ (by decide) h
  simp only [ctx, chunk_length]

theorem tls_interval {v : VA} (h : Within tlsBlock v) :
    0x50000000 ≤ v.toNat ∧ v.toNat < 0x50000000 + 0x840 := by
  apply interval rfl _ (by decide) h
  simp only [tlsBlock, chunk_length]

theorem scalar_interval {v : VA} (h : Within scalar.block v) :
    bias + Facts.dataSlot.value ≤ v.toNat ∧ v.toNat < bias + Facts.dataSlot.value + 40 := by
  apply interval rfl _ (by decide) h
  rw [scalar_bytes, chunk_length]

theorem disjoint (tables : Nat → Prop) :
    (bytes (input tables)).Pairwise fun b c => ∀ v, Within b v → ¬ Within c v := by
  rw [bytes_eq]
  have lo : bias + Facts.dataSlot.value + 40 ≤ 0x20000000 := by decide
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (by simp) .nil)))
  · intro b h v hf hv
    have := frame_interval hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · have := ctx_interval hv; omega
    · have := scalar_interval hv; omega
    · have := tls_interval hv; omega
  · intro b h v hc hv
    have := ctx_interval hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have := scalar_interval hv; omega
    · have := tls_interval hv; omega
  · intro b h v hs hv
    have := scalar_interval hs
    obtain rfl := List.mem_singleton.mp h
    have := tls_interval hv
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
