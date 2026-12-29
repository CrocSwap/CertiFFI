/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryJump
public import CertiFFI.Card.Entry.CallSafety.AnywhereCalls

/-! What the files of `memory` need besides AnywhereCalls.lean when several functions move by the same distance: the jump at the end, one
function alone, and calls in a function that does not sign its return address. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MemorySignedCall
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk
open CertiFFI.Card.Entry.CallSafety.SignedCall
set_option autoImplicit false

theorem pc_succ (base : BitVec 64) (t : Listing.Text) (i : Nat) :
    Layout.pc base t i + 4#64 = Layout.pc base t (i + 1) := by
  simp only [Layout.pc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem tailOK_shift (base addr : BitVec 64) (t : Listing.Text) (i : Nat) (target : BitVec 64) :
    KnownCall.tailOK (base + addr) t i (base + target) = KnownCall.tailOK addr t i target := by
  unfold KnownCall.tailOK
  congr 1
  cases t.op i <;> try rfl
  rename_i imm
  dsimp only
  rw [pc_shift, destination_shift]
  exact decide_eq_decide.mpr ⟨bv64_add_left_cancel, fun h => congrArg (base + ·) h⟩

/-- `returnsTo` stays the same if the called function and the place behind the call move by the same distance. -/
theorem returnsTo_shift (base off : BitVec 64) (text : Listing.Text) (w : Nat → Nat) (next : BitVec 64) :
    Claim.Code.returnsTo ⟨base + off, text, w⟩ (base + next) = Claim.Code.returnsTo ⟨off, text, w⟩ next := by
  unfold Claim.Code.returnsTo
  congr 1
  funext i
  dsimp only
  rw [pc_shift, bv64_bne_shift]
  congr 1
  split
  · rw [BitVec.add_assoc, bv64_bne_shift]
  · rfl

theorem allFit_single_moved {base : BitVec 64} {address : Nat} {t : Listing.Text} {w : Nat → Nat}
    (ok : Layout.movable address t = true) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    allFit [⟨base + BitVec.ofNat 64 address, t, w⟩] = true := by
  simp [allFit, Layout.fits_moved ok page low]

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
