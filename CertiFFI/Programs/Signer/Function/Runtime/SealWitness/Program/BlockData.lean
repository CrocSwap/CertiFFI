/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Setup
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Loads

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def Span (start size : Nat) (f : Nat → BitVec 8) : Prop :=
  start + size ≤ 2^55 ∧ pageCheck start size true false = true ∧
  ∀ i < size, virtualByte (BitVec.ofNat 64 (start + i)) = f i

theorem span_page {start size : Nat} {f : Nat → BitVec 8} (h : Span start size f)
    {i : Nat} (hi : i < size) :
    pageClass (page (BitVec.ofNat 64 (start + i))) = some (true,false) := by
  have := h.1
  apply pageCheck_sound h.2.1 <;> rw [BitVec.toNat_ofNat] <;> omega

theorem span_mem {start size : Nat} {f : Nat → BitVec 8} (h : Span start size f)
    {s : State} (read : Readback s) {i : Nat} (hi : i < size) :
    userMem s (BitVec.ofNat 64 (start + i)) = some (f i) :=
  (read.mem (mapped_of_page (span_page h hi))).trans (congrArg some (h.2.2 i hi))

theorem span_block {start size : Nat} {f : Nat → BitVec 8} (h : Span start size f)
    (pos : 0 < size) {s : State} {a : Input} (back : Backing a s) :
    BlockAt a s ⟨BitVec.ofNat 64 start, chunk size f, []⟩ := by
  have := h.1
  refine ⟨?_, ?_, ?_, by simp⟩
  · intro he
    have he' : (chunk size f).length = 0 := congrArg List.length he
    rw [chunk_length] at he'
    omega
  · change (BitVec.ofNat 64 start).toNat + (chunk size f).length ≤ _
    rw [chunk_length, BitVec.toNat_ofNat]; omega
  · intro i v hv
    change (chunk size f)[i]? = some v at hv
    have hi := (List.getElem?_eq_some_iff.mp hv).choose
    rw [chunk_length] at hi
    rw [chunk_get f hi] at hv
    cases Option.some.inj hv
    change byteAt a s (BitVec.ofNat 64 start + BitVec.ofNat 64 i) _
    rw [← BitVec.ofNat_add, ← h.2.2 i hi]
    exact back.byte (mapped_of_page (span_page h hi))

theorem high_contents {n : Nat} (lo : 0x20000000 ≤ n) (hi : n < 2^55) :
    virtualByte (BitVec.ofNat 64 n) =
    if 0x20010000 ≤ n ∧ n < 0x20010000 + 240 then contextByte (n - 0x20010000)
    else if n < 0x40000000 then octet (heapWord (n / 8 * 8)) (n % 8)
    else if 0x50000000 ≤ n ∧ n < 0x50000840 then tlsByte (n - 0x50000000)
    else if 0x7000f000 ≤ n ∧ n < 0x7000f000 + 432 then frameByte (n - 0x7000f000)
    else 0 := by
  have hx : bias + Facts.load0Filesz ≤ 0x20000000 ∧
      bias + Facts.load1Vaddr + Facts.load1Filesz ≤ 0x20000000 ∧
      bias + Facts.load2Vaddr + Facts.load2Memsz ≤ 0x20000000 := by decide
  unfold virtualByte
  dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem frameSpan : Span 0x7000f000 432 frameByte := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro i hi
  rw [high_contents (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem tlsSpan : Span 0x50000000 0x840 tlsByte := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro i hi
  rw [high_contents (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ctxSpan : Span 0x20010000 240 contextByte := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro i hi
  rw [high_contents (by omega) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
