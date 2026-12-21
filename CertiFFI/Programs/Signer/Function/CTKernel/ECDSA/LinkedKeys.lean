/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedTable
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.KernelSHAKeys

/-! Check all 256 deployed bytes of SHA256_K in little-endian word order. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness

def keyByte (i : Nat) := (constants (i / 4)).extractLsb' (8 * (i % 4)) 8

def matchChunk (off : Nat) (f : Nat → BitVec 8) :=
  (List.range 64).all fun i => decide (f i = keyByte (off + i))

theorem chunkBytes {off : Nat} {f : Nat → BitVec 8}
    (ok : matchChunk off f = true) (i : Nat) (hi : i < 64) :
    f i = keyByte (off + i) :=
  of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem chunk0 : matchChunk 0 bytes_shaKeys0 = true := by decide +kernel
theorem chunk64 : matchChunk 64 bytes_shaKeys64 = true := by decide +kernel
theorem chunk128 : matchChunk 128 bytes_shaKeys128 = true := by decide +kernel
theorem chunk192 : matchChunk 192 bytes_shaKeys192 = true := by decide +kernel

def chunkAt (read : Nat → BitVec 8) (off : Nat) : Prop :=
  ∀ i, i < 64 → read (off + i) = keyByte (off + i)

theorem selectChunk {mem : BitVec 64 → BitVec 8} {base addr : BitVec 64}
    {start off : Nat} {f : Nat → BitVec 8}
    (source : ∀ i, i < 64 → mem (addr + BitVec.ofNat 64 i) = f i)
    (ok : matchChunk off f = true)
    (place : base + BitVec.ofNat 64 (start + off) = addr) :
    chunkAt (fun i => mem (base + BitVec.ofNat 64 (start + i))) off := by
  intro i hi
  dsimp only
  rw [← Nat.add_assoc,BitVec.ofNat_add,← BitVec.add_assoc,place,source i hi]
  exact chunkBytes ok i hi

theorem combineChunks {read : Nat → BitVec 8} (a : chunkAt read 0)
    (b : chunkAt read 64) (c : chunkAt read 128) (d : chunkAt read 192)
    (i : Nat) (hi : i < 256) : read i = keyByte i := by
  by_cases x : i < 64
  · simpa only [Nat.zero_add] using a i x
  by_cases y : i < 128
  · simpa only [Nat.add_sub_of_le (show 64 ≤ i by omega)] using b (i - 64) (by omega)
  by_cases z : i < 192
  · simpa only [Nat.add_sub_of_le (show 128 ≤ i by omega)] using c (i - 128) (by omega)
  simpa only [Nat.add_sub_of_le (show 192 ≤ i by omega)] using d (i - 192) (by omega)

theorem keyByteAt (i j : Nat) (hj : j < 4) :
    keyByte (4 * i + j) = (constants i).extractLsb' (8 * j) 8 := by
  unfold keyByte
  rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

theorem witnessBytes (i : Nat) (hi : i < 256) :
    witnessImage.rodataByte (witnessLayout.sha256KOff + i) = keyByte i := by
  refine combineChunks
    (read := fun j => witnessImage.rodataByte (witnessLayout.sha256KOff + j)) ?_ ?_ ?_ ?_ i hi
  · exact selectChunk (base := witnessLayout.rodataBase) (start := witnessLayout.sha256KOff)
      virtual_shaKeys0 chunk0 (by decide +kernel)
  · exact selectChunk (base := witnessLayout.rodataBase) (start := witnessLayout.sha256KOff)
      virtual_shaKeys64 chunk64 (by decide +kernel)
  · exact selectChunk (base := witnessLayout.rodataBase) (start := witnessLayout.sha256KOff)
      virtual_shaKeys128 chunk128 (by decide +kernel)
  · exact selectChunk (base := witnessLayout.rodataBase) (start := witnessLayout.sha256KOff)
      virtual_shaKeys192 chunk192 (by decide +kernel)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
