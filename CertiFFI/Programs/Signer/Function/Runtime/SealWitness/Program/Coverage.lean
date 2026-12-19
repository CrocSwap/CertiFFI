/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.BlockRanges

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem range_bounds {lo v : VA} {n : Nat} (nowrap : lo.toNat + n ≤ 2^55)
    (h : InRange lo n v) : lo.toNat ≤ v.toNat ∧ v.toNat < lo.toNat + n := by
  obtain ⟨i,hi,rfl⟩ := h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem image_ranges {r : LaunchRecord} (place : Placement r) {v : VA} (img : (Lof r).image v) :
    mapped v ∧ v.toNat < 0x20000000 := by
  obtain ⟨o,ho,hv⟩ := img
  rw [place.base, ← BitVec.ofNat_add] at hv
  have anyRange {a n : Nat} {w x : Bool} (hc : pageCheck a n w x = true)
      (hb : a + n ≤ 0x20000000) (inside : InRange (BitVec.ofNat 64 a) n v) :
      mapped v ∧ v.toNat < 0x20000000 := by
    obtain ⟨l,u⟩ := range_bounds (by rw [BitVec.toNat_ofNat]; omega) inside
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at l u
    exact ⟨mapped_of_page (pageCheck_sound hc l u), by omega⟩
  simp only [protectedImage, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact anyRange roCheck (by decide) hv
  · exact anyRange textCheck (by decide) hv
  · exact anyRange relroCheck (by decide) hv
  · exact anyRange slotCheck (by decide) hv

theorem covered {r : LaunchRecord} (place : Placement r) {tables : Nat → Prop}
    {v : VA} (hv : held (input tables) r v) : mapped v := by
  rcases hv with hi | ⟨b,hb,hv⟩
  · exact (image_ranges place hi).1
  rw [bytes_eq] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have h := frame_interval hv
    exact mapped_of_page (pageCheck_sound frameSpan.2.1 h.1 h.2)
  · have h := ctx_interval hv
    exact mapped_of_page (pageCheck_sound ctxSpan.2.1 h.1 h.2)
  · have h := scalar_interval hv
    have full : Facts.load0Vaddr ≤ Facts.dataSlot.value ∧
        Facts.dataSlot.value + 40 ≤ Facts.load0Vaddr + Facts.load0Memsz := by decide
    exact mapped_of_page (pageCheck_sound roCheck (by omega) (by omega))
  · have h := tls_interval hv
    exact mapped_of_page (pageCheck_sound tlsSpan.2.1 h.1 h.2)

theorem frames {r : LaunchRecord} (place : Placement r) (tables : Nat → Prop) :
    ∀ b ∈ (input tables).stack, ∀ v, Within b v → (Lof r).stackResv v := by
  intro b hb v hv
  obtain rfl := List.mem_singleton.mp (show b ∈ [frame] from hb)
  have h := frame_interval hv
  change r.stackLo.toNat ≤ v.toNat ∧ v.toNat < r.stackHi.toNat
  rw [place.stackLo, place.stackHi]
  simp
  omega

theorem vvar_range {r : LaunchRecord} (place : Placement r) {v : VA}
    (h : InRange r.vvar vvarLen v) : 0x60000000 ≤ v.toNat ∧ v.toNat < 2^55 := by
  rw [place.vvar] at h
  have b := range_bounds (by decide) h
  have e : (0x60000000 : VA).toNat + vvarLen ≤ 2^55 := by decide
  exact ⟨b.1, Nat.lt_of_lt_of_le b.2 e⟩

theorem rseq_range {r : LaunchRecord} (place : Placement r) {v : VA}
    (h : InBuffers (linuxRseq r.rseqArea).kernelFields v) :
    0x50000840 ≤ v.toNat ∧ v.toNat < 2^55 := by
  obtain ⟨b, hb, hv⟩ := h
  rw [place.rseq] at hb
  have lim : 0x50000840 ≤ b.base.toNat ∧ b.base.toNat + b.len ≤ 2^55 := by
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have t := range_bounds lim.2 (v := v) hv
  omega

theorem live {r : LaunchRecord} (place : Placement r) (tables : Nat → Prop) :
    ∀ b ∈ (input tables).live, b.addr.toNat % 8 = 0 ∧
    ∀ v, Within b v → ¬ (Lof r).stackResv v ∧ ¬ (Lof r).image v ∧
      ¬ (Lof r).envPages v ∧ SignerFootprint r v := by
  intro b hb
  obtain rfl := List.mem_singleton.mp (show b ∈ [ctx] from hb)
  refine ⟨by decide, ?_⟩
  intro v hv
  have h := ctx_interval hv
  refine ⟨?_, ?_, ?_, Nat.testBit_lt_two_pow (by omega), ?_, ?_⟩
  · intro bad
    have t : r.stackLo.toNat ≤ v.toNat := bad.1
    rw [place.stackLo] at t
    have : (0x70000000 : VA).toNat = 0x70000000 := rfl
    omega
  · intro bad
    have := (image_ranges place bad).2
    omega
  · rintro (var | so)
    · have := vvar_range place var
      omega
    · rw [place.vdso] at so
      have t := range_bounds (by decide) so
      have : (0x60010000 : VA).toNat = 0x60010000 := rfl
      omega
  · rintro ⟨w,eq,var⟩
    have := vvar_range place var
    omega
  · rintro ⟨w,eq,rs⟩
    have := rseq_range place rs
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
