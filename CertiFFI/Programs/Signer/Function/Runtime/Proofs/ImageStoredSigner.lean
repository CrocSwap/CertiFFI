/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Proofs.ImageStored
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
/-!
# The signer image's stored content by construction (ImageAtLaunch witness P1, boss 00:41Z)

`SignerImage.segments` (07fea54d's four PT_LOADs) are pairwise VA-disjoint and fit below `2 ^ 64`
(`decide` reads only the offsets and sizes, never the hex data). So for any base `b`,
`imageStored hexByteAt b SignerImage.segments` returns exactly what `ImageAtLaunch` asks of the
launch content: the file byte (`hexByteAt`) below `filesz`, zero up to `memsz`. A launch record
whose stored content is this lookup meets both content conjuncts of `ImageAtLaunch` with no
literal copy of the image and no per-byte proof.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Generic.Abi

theorem signer_segsDisjoint : SegsDisjoint SignerImage.segments := by decide

theorem signer_segsFit : SegsFit SignerImage.segments := by decide

/-- The file bytes of a signer segment, at any base. -/
theorem signer_imageStored_file (b : BitVec 64) {seg : Seg} (hs : seg ∈ SignerImage.segments)
    {j : Nat} (hj : j < seg.2.1) :
    imageStored hexByteAt b SignerImage.segments (b + BitVec.ofNat 64 (seg.1 + j)) =
      hexByteAt seg.2.2.2 j := by
  have hm : j < seg.2.2.1 := by
    have h : ∀ s ∈ SignerImage.segments, s.2.1 ≤ s.2.2.1 := by decide
    exact Nat.lt_of_lt_of_le hj (h seg hs)
  rw [imageStored_seg hexByteAt b _ signer_segsDisjoint signer_segsFit hs hm]
  simp [hj]

/-- The zero tail `[filesz, memsz)` of a signer segment, at any base. -/
theorem signer_imageStored_tail (b : BitVec 64) {seg : Seg} (hs : seg ∈ SignerImage.segments)
    {j : Nat} (hf : seg.2.1 ≤ j) (hj : j < seg.2.2.1) :
    imageStored hexByteAt b SignerImage.segments (b + BitVec.ofNat 64 (seg.1 + j)) = some 0 := by
  rw [imageStored_seg hexByteAt b _ signer_segsDisjoint signer_segsFit hs hj]
  simp [Nat.not_lt.mpr hf]

end CertiFFI.Programs.Signer.Runtime
