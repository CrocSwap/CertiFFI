/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryStatic
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false

/-- The index and length of a chunk count instructions, the symbol offset counts bytes. -/
def WordChunk (off : Nat) (words : Nat → BitVec 32) (start n : Nat) : Prop :=
  ∀ i < n, imageWord witnessImage (off + 4 * (start + i)) = words (start + i) ∧
    LineCert.WordStatic (words (start + i))

def checkChunk (bytes : Nat → BitVec 8) (words : Nat → BitVec 32) (start n : Nat) : Bool :=
  (List.range n).all fun i =>
    let k := 4 * i
    decide (codeWord (bytes k) (bytes (k + 1)) (bytes (k + 2)) (bytes (k + 3)) = words (start + i)) &&
      staticCheck (words (start + i))

variable {off start n m : Nat} {words : Nat → BitVec 32}

theorem WordChunk.checked {bytes : Nat → BitVec 8} {addr : BitVec 64}
    (slice : ∀ i < 4 * n, virtualByte (addr + BitVec.ofNat 64 i) = bytes i)
    (base : witnessLayout.textBase + BitVec.ofNat 64 (off + 4 * start) = addr)
    (ok : checkChunk bytes words start n = true) : WordChunk off words start n := by
  intro i hi
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨?_,static_of_check h.2⟩
  have read (j : Nat) (hj : j < 4) :
      witnessImage.codeByte (off + 4 * (start + i) + j) = bytes (4 * i + j) := by
    simp only [witnessImage]
    rw [show off + 4 * (start + i) + j = off + 4 * start + (4 * i + j) by omega,
      BitVec.ofNat_add,← BitVec.add_assoc,base]
    exact slice (4 * i + j) (by omega)
  unfold imageWord
  have first := read 0 (by decide)
  simp only [Nat.add_zero] at first
  rw [first,read 1 (by decide),read 2 (by decide),read 3 (by decide)]
  exact h.1

theorem WordChunk.join (a : WordChunk off words start n)
    (b : WordChunk off words (start + n) m) : WordChunk off words start (n + m) := by
  intro i hi
  by_cases lt : i < n
  · exact a i lt
  · have h := b (i - n) (by omega)
    rwa [show start + n + (i - n) = start + i by omega] at h

theorem WordChunk.symbol (h : WordChunk off words 0 n) (align : off % 4 = 0)
    (fit : off + 4 * n ≤ witnessLayout.textLen) :
    ImageSymbol witnessLayout witnessImage off n words := by
  unfold WordChunk at h
  simp only [Nat.zero_add] at h
  exact ⟨align,fit,fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
