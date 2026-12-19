/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Backing
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Image
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealLayout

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

theorem widthWord : wordCheck (pointer SealFacts.maxAddressOff)
    (BitVec.ofNat 64 (2^43)) = true := by decide +kernel

theorem mapWord : wordCheck (pointer Facts.miPageMapOff) 0x30000000 = true := by decide +kernel

theorem ownerWords : wordCheck 0x20000000 0x50000800 = true ∧
    wordCheck 0x20020000 0x50000800 = true ∧
    wordCheck 0x20040000 0x50000800 = true := by decide +kernel

def counter (i : Nat) : VA :=
  pointer (Facts.mi.processHeapMain + SealFacts.counterOff + SealFacts.stride * i)

theorem counterWords : ((List.range (SealFacts.lastBin + 1)).all fun i =>
    wordCheck (counter i) 0) = true := by decide +kernel

theorem dimensions {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) : T3.dimensions r 43 s := by
  refine ⟨by decide, by decide, ?_⟩
  change WordAt s (addr r SealFacts.maxAddressOff) _
  rw [pointer_eq base]
  exact wordCheck_sound read widthWord

theorem counters {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) :
    ∀ v ∈ (T3.layout r 43).abandoned, WordAt s v 0 := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := (T3.counter_coverage r 43 v).mp hv
  change WordAt s (addr r _) _
  rw [pointer_eq base]
  exact wordCheck_sound read (List.all_eq_true.mp counterWords i (List.mem_range.mpr (by omega)))

theorem heapRange : pageCheck 0x30000000 0x30000 true false = true := by decide +kernel

theorem heapRead {s : State} (read : Readback s) {p : VA}
    (hl : 0x30000000 ≤ p.toNat) (hu : p.toNat + 8 ≤ 0x30030000)
    (ha : p.toNat % 8 = 0) : WordAt s p (heapWord p.toNat) := by
  apply read.word
  intro i hi
  dsimp only
  have hp : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨mapped_of_page (pageCheck_sound heapRange (by omega) (by omega)), ?_⟩
  have hx : bias + Facts.load0Filesz ≤ 0x20000000 ∧
      bias + Facts.load1Vaddr + Facts.load1Filesz ≤ 0x20000000 ∧
      bias + Facts.load2Vaddr + Facts.load2Memsz ≤ 0x20000000 := by decide
  unfold virtualByte
  dsimp only
  rw [hp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show (p.toNat + i) / 8 * 8 = p.toNat by omega,
    show (p.toNat + i) % 8 = i by omega]

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
