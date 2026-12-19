/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealScanProof

public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealScanFixture

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan.Control
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi

/-- An occupied two-level map, valid zero slots and an aliased live page.
The negative cases remove interior bytes of zero words, set a flag on a later
owner, change TLS, or change only the last counter. A truncated layout misses
that last mutation, which is why applications must use the image layout. -/
theorem scan_controls :
    check small (sample 0 0) 192 = true ∧
    check small (sample 44 0) 192 = false ∧
    check small (sample 109 0) 192 = false ∧
    check small (sample 0 136) 192 = false ∧
    check small (sample 0 0) 193 = false ∧
    check small (sample 0 168) 192 = false ∧
    check { small with abandoned := [160] } (sample 0 168) 192 = true ∧
    (sample 0 0).mem 136 ≠ (sample 0 136).mem 136 := by
  decide +kernel

/-- Two synthetic max-address reads at one slot. Both widths satisfy the
image bounds. Applying reject_mixed_width to actual hits still needs the two
corresponding state reads, not just these fixture bytes. -/
theorem width_control :
    ∃ v t : View, v ≠ t ∧ SealFacts.minBits ≤ 43 ∧ 48 ≤ SealFacts.maxBits ∧
      read64 v 256 = some (BitVec.ofNat 64 (2 ^ 43)) ∧
      read64 t 256 = some (BitVec.ofNat 64 (2 ^ 48)) ∧
      ¬ ∃ bits : Nat, read64 v 256 = some (BitVec.ofNat 64 (2 ^ bits)) ∧
        read64 t 256 = some (BitVec.ofNat 64 (2 ^ bits)) := by
  let v := { sample 0 0 with mem := fun p => some (if p = 261 then 8 else 0) }
  let t := { sample 0 0 with mem := fun p => some (if p = 262 then 1 else 0) }
  have hv : read64 v 256 = some (BitVec.ofNat 64 (2 ^ 43)) := by decide +kernel +revert
  have ht : read64 t 256 = some (BitVec.ofNat 64 (2 ^ 48)) := by decide +kernel +revert
  have diff : read64 v 256 ≠ read64 t 256 := by rw [hv, ht]; decide
  refine ⟨v, t, fun e => diff (congrArg (fun w => read64 w 256) e), by decide, by decide,
    hv, ht, ?_⟩
  rintro ⟨_, h, h'⟩
  exact diff (h.trans h'.symm)

end CertiFFI.Programs.Signer.Runtime.T3.Scan.Control
