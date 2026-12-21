/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarView
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Read the two scalar input pairs from the 32-byte message view. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


namespace ScalarView

def word (f : Nat → BitVec 8) (k : Nat) :=
  BitVec.ofNat 64 ((f k).toNat + (f (k+1)).toNat * 2^8 + (f (k+2)).toNat * 2^16 +
    (f (k+3)).toNat * 2^24 + (f (k+4)).toNat * 2^32 + (f (k+5)).toNat * 2^40 +
    (f (k+6)).toNat * 2^48 + (f (k+7)).toNat * 2^56)

theorem word_bits (f : Nat → BitVec 8) (k : Nat) :
    word f k = f (k+7) +++ f (k+6) +++ f (k+5) +++ f (k+4) +++
      f (k+3) +++ f (k+2) +++ f (k+1) +++ f k := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_ofNat,joinNat]
  omega

theorem word_byte (f : Nat → BitVec 8) (k j : Nat) (hj : j < 8) :
    (word f k).extractLsb' (8*j) 8 = f (k+j) := by
  have split : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rw [word_bits]
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact BitVec.extractLsb'_append_eq_right
  · iterate 1 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 2 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 3 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 4 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 5 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 6 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · iterate 7 rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    simp

def pair (f : Nat → BitVec 8) (k : Nat) : BitVec 128 := word f (k+8) +++ word f k

theorem pair_byte (f : Nat → BitVec 8) (k j : Nat) (hj : j < 16) :
    (pair f k).extractLsb' (8*j) 8 = f (k+j) := by
  unfold pair
  by_cases lo : j < 8
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega),word_byte f k j lo]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),show 8*j-64 = 8*(j-8) by omega,
      word_byte _ _ _ (by omega),show k+8+(j-8) = k+j by omega]

def get (b : Bytes 32) (i : Nat) : BitVec 8 :=
  if h : i < 32 then (Reduction.octets b)[i] else 0

structure Reads (s₀ : State) (p : BitVec 64) : Prop where
  normal : Compression.Normal s₀ p 32
  low : p.toNat + 32 ≤ 2 ^ 55

theorem Reads.pairAt {s₀ : State} {p : BitVec 64} (h : Reads s₀ p) (k : Nat) (hk : k ≤ 16)
    {V : Walk.Bytes} {d : BitVec 128}
    (read : ∀ j, j < 16 → V (p + BitVec.ofNat 64 (k+j)) = some (d.extractLsb' (8*j) 8)) :
    ReadOK s₀ V (p + BitVec.ofNat 64 k) 16 d := by
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact read j hj
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.normal _ (by omega)
  · have low := h.low
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem Reads.input {s₀ : State} {p : BitVec 64} (h : Reads s₀ p)
    {V : Walk.Bytes} {b : Bytes 32} (buf : Buffer V p b) (k : Nat) (hk : k ≤ 16) :
    ReadOK s₀ V (p + BitVec.ofNat 64 k) 16 (pair (get b) k) := by
  apply h.pairAt k hk
  intro j hj
  have bound : k+j < 32 := by omega
  rw [pair_byte _ _ _ hj,get,dite_eq_left bound]
  simp only [Reduction.octets,Vector.getElem_ofFn]
  exact buf ⟨k+j,bound⟩

open CertiFFI.Math.Limbs4

theorem Reads.limbs {s₀ : State} {p : BitVec 64} (h : Reads s₀ p)
    {V : Walk.Bytes} {a : Limbs4} (buf : ScalarAt V p a.val) :
    ReadOK s₀ V p 16 (a.d1 +++ a.d0) ∧
    ReadOK s₀ V (p + 16#64) 16 (a.d3 +++ a.d2) := by
  constructor
  · have lo : ReadOK s₀ V (p + 0#64) 16 (a.d1 +++ a.d0) := by
      apply h.pairAt 0 (by decide)
      intro j hj
      rw [buf _ (by omega),bits,BitVec.extractLsb'_append_eq_of_add_le (by omega),Nat.zero_add]
    simpa using lo
  · apply h.pairAt 16 (by decide)
    intro j hj
    rw [buf _ (by omega),bits,BitVec.extractLsb'_append_eq_of_le (by omega),
      show 8*(16+j)-(64+64) = 8*j by omega]

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
