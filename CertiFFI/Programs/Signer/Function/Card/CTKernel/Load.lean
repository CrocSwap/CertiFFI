/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryChunks

/-! The signing kernel at any page-aligned load address. Facts about calls and constants are proved for
every `Load`. The example machine lives at one address and uses `Load.signed`. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The load address: a multiple of the page size. The code and the constants have low addresses. The sums are
taken modulo 2^64, as the machine does, so that no further condition on `bias` is needed. -/
class Load where
  bias : Nat
  page : bias % 4096 = 0
  low : (bias + Facts.ct.envelope) % 2^64 + 2^25 ≤ 2^55
  data : (bias + Facts.ct.gTable) % 2^64 + 2^25 ≤ 2^55

namespace Load

/-- The address of the example machine. Only files about that machine use it, as a local instance. -/
@[reducible] def signed : Load := ⟨Seal.ProgramWitness.bias, by decide +kernel, by decide +kernel, by decide +kernel⟩

variable [L : Load]

def textAt : BitVec 64 := BitVec.ofNat 64 (L.bias + Facts.ct.envelope)

/-- The addresses of the first instruction and of the first constant, as numbers. -/
def origin : Nat := (L.bias + Facts.ct.envelope) % 2^64
def constants : Nat := (L.bias + Facts.ct.gTable) % 2^64

theorem origin_low : L.origin + 2^25 ≤ 2^55 := L.low
theorem constants_low : L.constants + 2^25 ≤ 2^55 := L.data

theorem envelopeSmall : Facts.ct.envelope < 2^23 := by decide +kernel
theorem envelopeAligned : Facts.ct.envelope % 4 = 0 := by decide +kernel

theorem toNat_at {k : Nat} (h : k < 2^23) :
    (textAt + BitVec.ofNat 64 k).toNat = L.origin + k := by
  have := L.low
  unfold origin
  unfold textAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

def layout : CtKernelLayout :=
  { witnessLayout with
    textBase := textAt
    rodataBase := BitVec.ofNat 64 (L.bias + Facts.ct.gTable)
    text_align := by
      have h := toNat_at (L := L) (k := 0) (by decide)
      have := L.page
      have := envelopeAligned
      unfold origin at h
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
      omega }

theorem layout_signed : @layout signed = witnessLayout := rfl

/-- The instruction words do not depend on the address. -/
theorem symbol {off n : Nat} {words : Nat → BitVec 32}
    (h : ImageSymbol witnessLayout witnessImage off n words) :
    ImageSymbol layout witnessImage off n words := ⟨h.aligned, h.fits, h.wordsAt, h.static⟩

theorem low55 {k : Nat} (h : k < 2^23) : (textAt + BitVec.ofNat 64 k).toNat < 2^55 := by
  rw [toNat_at h]
  have := L.origin_low
  omega

/-- A branch reaches its target at every address if it does so at address zero. -/
theorem destination {src dst : Nat} {imm : BitVec 26}
    (h : Table.destination (BitVec.ofNat 64 src) imm = BitVec.ofNat 64 dst) :
    Table.destination (textAt + BitVec.ofNat 64 src) imm = textAt + BitVec.ofNat 64 dst := by
  unfold Table.destination at *
  rw [BitVec.add_assoc, h]

end Load
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
