/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadOffset
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadTable

/-! The bases used by the entry proof are the bases of the listings, at every load address. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.CTKernel CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem assoc (x a e : BitVec 64) : x + a - e = x + (a - e) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

variable [L : Load]

theorem unitBase (t : Listing.Text) (u : BitVec 64)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry = u) = true) :
    base t = Load.layout.textBase + u := by
  rw [← of_decide_eq_true h]
  exact assoc _ _ _

theorem innerSame (t : Listing.Text)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry =
      BitVec.ofNat 64 witnessLayout.innerOff - CtEcdsaSignInner.entry) = true) :
    base t = innerBase Load.layout := by
  rw [unitBase t _ h]
  exact (assoc _ _ _).symm

theorem envSame (t : Listing.Text)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry =
      BitVec.ofNat 64 witnessLayout.envOff - CtEcdsaSignEnvelope.entry) = true) :
    base t = envBase Load.layout := by
  rw [unitBase t _ h]
  exact (assoc _ _ _).symm

/-- The table address that the code computes. -/
theorem tableAt (t : Listing.Text)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry =
      BitVec.ofNat 64 Symbols.ctEcmultGenOff - CtEcmultGen.entry) = true) :
    EC.tableAddress (base t) =
      Load.layout.rodataBase + BitVec.ofNat 64 (Load.layout.gTableOff + 72) := by
  rw [unitBase t _ h]
  exact LoadTable.pointTable

theorem shaTableAt (t : Listing.Text)
    (h : decide (BitVec.ofNat 64 (locate t) - t.entry = ECDSA.Linked.shaUnit) = true) :
    SHA.Compression.tableAddress (base t) =
      Load.layout.rodataBase + BitVec.ofNat 64 Load.layout.sha256KOff := by
  rw [unitBase t _ h]
  exact LoadTable.shaTable

/-- A constant lies `k` bytes after the start of the constants. -/
theorem constant_nat {k : Nat} (h : k < 2^23) :
    (Load.layout.rodataBase + BitVec.ofNat 64 k).toNat = L.constants + k := by
  have := L.data
  unfold Load.constants
  show (BitVec.ofNat 64 (L.bias + Facts.ct.gTable) + _).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem constantLow {k n : Nat} (h : decide (k < 2^23 ∧ n < 2^23) = true) :
    (Load.layout.rodataBase + BitVec.ofNat 64 k).toNat + n ≤ 2^55 := by
  have h := of_decide_eq_true h
  have := L.constants_low
  rw [constant_nat h.1]
  omega

theorem constantAligned {k : Nat}
    (h : decide (k < 2^23 ∧ (Facts.ct.gTable + k) % 8 = 0) = true) :
    (Load.layout.rodataBase + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have h := of_decide_eq_true h
  have := L.page
  rw [constant_nat h.1]
  unfold Load.constants
  omega

/-- Equality of two bases by their distance from the start of the code. -/
macro "same_base" : tactic => `(tactic| first
  | (with_reducible refine innerSame _ ?_); decide +kernel
  | (with_reducible refine (innerSame _ ?_).symm); decide +kernel
  | (with_reducible refine envSame _ ?_); decide +kernel
  | (with_reducible refine (envSame _ ?_).symm); decide +kernel
  | (with_reducible refine baseSame _ _ ?_); decide +kernel
  | (with_reducible refine unitBase _ _ ?_); decide +kernel
  | (with_reducible refine (unitBase _ _ ?_).symm); decide +kernel)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
