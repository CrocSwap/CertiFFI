/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVUser
public import CertiFFI.Card.OS.Standard.V1Abi

open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract
open CertiFFI.Card.Rules.Std.UserView.Abi CertiFFI.Card.OS.Standard
set_option autoImplicit false

/-- B2 at the actual entry index. The ABI entry already checks execution
permission on every code byte, and both four-word reads include their last
byte. No assertion about an earlier or later mapping is needed here. -/
theorem resident_of_entry {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    {base pa pb ret lb : BitVec 64} {img : Image} {s : State}
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s)) :
    ResidentX base pa pb s := by
  have code (j : Nat) (hj : j < 140) :
      (el0ReadByte? s (base + BitVec.ofNat 64 j)).isSome ∧
      (el0FetchPA? s (base + BitVec.ofNat 64 j)).isSome := by
    have bound : j < img.code.length := by rw [entry.codeIs, codeBytes_length]; exact hj
    obtain ⟨rd, ex⟩ := entry.code.2 j bound
    rw [entry.start] at rd ex
    exact ⟨Option.isSome_iff_exists.mpr ⟨_, rd⟩, abiView_exec s _ ex⟩
  have obj (p : BitVec 64) (w : Nat → BitVec 64)
      (reads : ∀ q < 4, read64 (abiView (userSide s)) (addr p (8 + 8 * q)) = some (w q))
      (i : Nat) (hi : i < 32) :
      (el0ReadByte? s (p + 8 + BitVec.ofNat 64 i)).isSome := by
    have byte := CertiFFI.Card.Rules.Release.Export.AbiBytes.read64_bytes
      (reads (i / 8) (by omega)) (i % 8) (by omega)
    rw [addr_addr, show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega, addr_eq] at byte
    exact Option.isSome_iff_exists.mpr ⟨_, byte⟩
  exact residentX_of_pointwise (fun j hj => (code j hj).1)
    (obj pa _ entry.objA) (obj pb _ entry.objB) (fun j hj => (code j hj).2)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
