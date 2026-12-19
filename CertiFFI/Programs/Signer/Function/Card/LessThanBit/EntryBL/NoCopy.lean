/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Proofs.PackedSearch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.PackedSearch CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem shapes : SignerFacts.lessThanBit.loads.all (fun s =>
    decide (s.1.2.1 ≤ 4096 * 16 * 64) && shape s.1.2.1 s.1.2.2.2) = true := by
  decide +kernel

theorem checked_no_copy (checked : ∀ i < 64, dataBand i = true)
    {seg : CertiFFI.Abi.SegOf (List (List Nat)) × Nat}
    (loaded : seg ∈ SignerFacts.lessThanBit.loads) {j : Nat} (hj : j < seg.1.2.1) :
    window seg.1.2.2.2 (j/4096) (j%4096/32) (j%32) ≠ Facts.lessThanBitOff := by
  have h := List.all_eq_true.mp shapes _ loaded
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ns,n,hc,hp⟩ := shape_at h.2 hj
  let b := j / (4096 * 16)
  have size := h.1
  have ok := List.all_eq_true.mp (checked b (by unfold b; omega)) _ loaded
  exact check_sound ok (by decide +kernel) (by unfold b; omega) (by unfold b; omega)
    hc hp (by omega)
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
