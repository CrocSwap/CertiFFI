/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Hex
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ImageStoredSigner

public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open IsaWitness.Release.Export.T3NLaunch
set_option autoImplicit false

/-- A byte in both a load segment and the mapped entry page must
come from the executable segment's file data. -/
theorem entry_segment {seg : Nat × Nat × Nat × String}
    (hs : seg ∈ SignerImage.segments) {j i : Nat} (hj : j < seg.2.2.1)
    (hi : i < 4096)
    (eq : seg.1 + j = Facts.entryOff - 192 + i) :
    j < seg.2.1 ∧ hexByteAt seg.2.2.2 j = some (codeByte i) := by
  simp only [SignerImage.segments,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl <;>
    simp only [Facts.entryOff] at hj eq ⊢
  · omega
  · have he : i = 192 + j := by omega
    exact ⟨by omega, he.symm ▸ hex_entry j (by omega)⟩
  · omega
  · omega

open OSWitness.Contract (userSide)
open CertiFFI.Generic.Abi OSWitness.Standard.Call OSWitness.Linux
open IsaWitness.Std (State)

theorem image_of_page {r : LaunchRecord} {k : LinuxK} {s : State}
    (pc : s.regs._PC = r.base + BitVec.ofNat 64 Facts.entryOff)
    (el : s.regs.PSTATE.EL = 0#2)
    (stored : k.stored = imageStored hexByteAt r.base SignerImage.segments)
    (low : r.base.toNat + Facts.span < 2^48)
    (page : ∀ (va : BitVec 64) b, va.toNat < 2^48 → (userSide s).mem va = some b →
      ∃ i < 4096, va = r.base + BitVec.ofNat 64 (Facts.entryOff - 192 + i) ∧ b = codeByte i) :
    ImageAtLaunch r k s := by
  have content {seg : Seg} (hs : seg ∈ SignerImage.segments) {j : Nat} (hj : j < seg.2.2.1) :
      let va := r.base + BitVec.ofNat 64 (seg.1+j)
      callContent r.os (.running k s) va = imageStored hexByteAt r.base SignerImage.segments va := by
    let va := r.base + BitVec.ofNat 64 (seg.1+j)
    change ((userSide s).mem va <|> k.stored va) = _
    rw [stored]
    cases h : (userSide s).mem va with
    | none => rfl
    | some b =>
      have bound : ∀ z ∈ SignerImage.segments, z.1 + z.2.2.1 ≤ Facts.span := by decide
      have small : va.toNat < 2^48 := by
        have size := bound seg hs
        simp only [va, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      obtain ⟨i,hi,he,rfl⟩ := page va b small h
      have he' := congrArg (fun x => (x-r.base).toNat) he
      have fit := signer_segsFit seg hs
      have lo : seg.1 + j < 2^64 := by omega
      have hi' : Facts.entryOff - 192 + i < 2^64 := by unfold Facts.entryOff; omega
      simp only [va, BitVec.add_comm r.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt hi'] at he'
      obtain ⟨file,eq⟩ := entry_segment hs hj hi he'
      exact (signer_imageStored_file r.base hs file).trans eq |>.symm
  refine ⟨?_,?_,(IsaWitness.Release.Export.SvebAbiView.abiView_pc s el).trans pc⟩
  · intro seg hs j hj
    have h : ∀ z ∈ SignerImage.segments, z.2.1 ≤ z.2.2.1 := by decide
    exact (content hs (Nat.lt_of_lt_of_le hj (h seg hs))).trans (signer_imageStored_file _ hs hj)
  · intro seg hs j hf hj
    exact (content hs hj).trans (signer_imageStored_tail _ hs hf hj)

theorem image_launch {r : LaunchRecord} {k : LinuxK}
    (base : r.base = entry - BitVec.ofNat 64 Facts.entryOff)
    (stored : k.stored = imageStored hexByteAt r.base SignerImage.segments) :
    ImageAtLaunch r k launch := by
  apply image_of_page _ el0_launch stored
  · rw [base]; decide
  · intro va b low h
    change IsaWitness.Std.Translate.el0ReadByte? launch va = some b at h
    by_cases hp : va.toNat / 4096 = entryPage / 4096
    · let i := va.toNat % 4096
      have hi : i < 4096 := Nat.mod_lt _ (by decide)
      have he : va = BitVec.ofNat 64 (entryPage + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        unfold i entryPage at *
        omega
      refine ⟨i,hi,?_,?_⟩
      · rw [base,he]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        unfold Facts.entryOff entryPage entry
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · rw [he] at h
        exact Option.some.inj (h.symm.trans (readPage i hi).1)
    · rw [read_off va low hp] at h
      cases h
  · rw [pc_launch,base,BitVec.sub_add_cancel]

end CertiFFI.Programs.Signer.Runtime.T3
