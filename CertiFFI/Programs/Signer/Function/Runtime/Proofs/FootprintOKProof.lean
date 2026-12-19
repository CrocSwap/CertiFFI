/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims

/-!
# CertiFFI.Programs.Signer.Function.Runtime.Proofs.FootprintOKProof (D2592 M1 / L07)

Proves `FootprintOK r.vvar (SignerFootprint r)` for every `LaunchRecord r` (both `low` and
`noVvar`), together with positive occupancy and negative controls (last vvar byte, top-byte
alias of the last vvar byte, and high-half VA with bit 55 set).
-/

public section
namespace CertiFFI.Programs.Signer.Runtime
open OSWitness.Machine OSWitness.Contract
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- **M1 / L07 (`FootprintOK`)**: `SignerFootprint r` satisfies `FootprintOK r.vvar`
unconditionally for any `LaunchRecord r`: bit 55 is clear and the entire `[vvar]` interval
(including all top-byte aliases) is excluded. -/
theorem signerFootprint_ok (r : LaunchRecord) : FootprintOK r.vvar (SignerFootprint r) where
  low := fun _ h => h.1
  noVvar := fun va h hv => by
    obtain ⟨b, hb, i, hi, rfl⟩ := hv
    have hbeq : b = ⟨r.vvar, OSWitness.Linux.vvarLen⟩ := by simpa using hb
    subst hbeq
    exact h.2.1 ⟨r.vvar + BitVec.ofNat 64 i, rfl, i, hi, rfl⟩

/-- Negative control (M1 / L07): the last byte of `[vvar]` (`r.vvar + vvarLen - 1`) is excluded
from `SignerFootprint r`. -/
theorem signerFootprint_excludes_vvar_last (r : LaunchRecord) :
    ¬ SignerFootprint r (r.vvar + BitVec.ofNat 64 (OSWitness.Linux.vvarLen - 1)) := by
  intro h
  have hlen : 0 < OSWitness.Linux.vvarLen := by decide
  exact h.2.1 ⟨r.vvar + BitVec.ofNat 64 (OSWitness.Linux.vvarLen - 1), rfl,
    OSWitness.Linux.vvarLen - 1, by omega, rfl⟩

private theorem topByteBit_low_false (k : Nat) (hk : k < 56) :
    ((1#64 <<< 56 : BitVec 64)).getLsbD k = false := by
  have hall : (List.range 56).all (fun i => !((1#64 <<< 56 : BitVec 64)).getLsbD i) = true := by
    decide
  have hmem := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  simpa using hmem

/-- Negative control (M1 / L07, TBI0 alias): a differing top-byte alias of the last `[vvar]`
byte (`(r.vvar + vvarLen - 1) ||| (1 <<< 56)`) is also excluded from `SignerFootprint r`. -/
theorem signerFootprint_excludes_vvar_topByte_alias (r : LaunchRecord) :
    ¬ SignerFootprint r ((r.vvar + BitVec.ofNat 64 (OSWitness.Linux.vvarLen - 1)) ||| (1#64 <<< 56)) := by
  intro h
  have hlen : 0 < OSWitness.Linux.vvarLen := by decide
  refine h.2.1 ⟨r.vvar + BitVec.ofNat 64 (OSWitness.Linux.vvarLen - 1), ?_,
    OSWitness.Linux.vvarLen - 1, by omega, rfl⟩
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, BitVec.toNat_or, Nat.testBit_or, BitVec.testBit_toNat]
  by_cases hk : k < 56
  · have h1 : (72057594037927936#64 : BitVec 64).getLsbD k = false := topByteBit_low_false k hk
    simp [hk, h1]
  · simp [hk]

/-- Negative control (M1 / L07, B32): a high-half address (bit 55 set) is excluded from
`SignerFootprint r`. -/
theorem signerFootprint_excludes_highHalf (r : LaunchRecord) :
    ¬ SignerFootprint r (1#64 <<< 55) := by
  intro h
  have hbit : ((1#64 <<< 55 : BitVec 64)).getLsbD 55 = true := by decide
  rw [h.1] at hbit
  cases hbit

/-- Positive occupancy control (M1 / L07): `0x80#64` belongs to `SignerFootprint r` whenever
`r.vvar = 0x10000#64` and `r.rseqArea = 0x20000#64`. -/
theorem signerFootprint_inhabited_example (r : LaunchRecord)
    (hv : r.vvar = 0x10000#64) (hr : r.rseqArea = 0x20000#64) :
    SignerFootprint r 0x80#64 := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨w, hmod, j, hj, rfl⟩
    rw [hv] at hmod
    have hlen : OSWitness.Linux.vvarLen < 0x10000 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hmod
    omega
  · rintro ⟨w, hmod, b, hb, j, hj, rfl⟩
    rw [hr] at hb
    simp only [OSWitness.Linux.linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only at hj
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hmod
      omega)

end CertiFFI.Programs.Signer.Runtime
