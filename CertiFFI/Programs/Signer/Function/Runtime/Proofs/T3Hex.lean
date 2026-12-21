/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Hex0
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Hex1
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2

public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch SignerImage
set_option autoImplicit false
open EntryHex

private theorem entryPrefix {a b : String} {xs : List String}
    (h0 : Good codeByte a 1280 48) (h1 : Good codeByte b 3488 48) (j : Nat) (hj : j < 2816) :
    hexByteAt (String.join (a::b::xs)) j = some (codeByte (1280+j)) := by
  obtain ⟨la,va⟩ := h0
  obtain ⟨lb,vb⟩ := h1
  have len : 2*j+1 < (a.toList ++ b.toList).length := by
    rw [List.length_append, String.length_toList, String.length_toList]; omega
  have check := appCheck a.toList b.toList 1280 2208 (by rw [String.length_toList, la]) va vb
  have h := valid check len (by omega)
  rw [String.join_cons, String.join_cons, ← String.append_assoc]
  unfold hexByteAt
  rw [ite_eq_left (by rw [String.length_append,String.length_append]; omega)]
  simp only [String.toList_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left len, List.getElem?_append_left (Nat.lt_trans (Nat.lt_succ_self _) len)]
  exact congrArg some h

/-- The mapped page overlaps the file-backed executable segment for
2816 bytes. Both lookups refer to the pinned signer-v2 data. -/
theorem hex_entry (j : Nat) (hj : j < 0xb00) :
    hexByteAt SignerImage.seg1 j = some (codeByte (0x500 + j)) := by
  unfold SignerImage.seg1
  exact entryPrefix first second j hj
end CertiFFI.Programs.Signer.Runtime.T3
