/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryJump
public import CertiFFI.Card.Entry.CallSafety.AnywhereCalls

/-! What the files of `memory` need besides AnywhereCalls.lean when several functions move by the same distance: the jump at the end, and one
function alone. -/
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

theorem allFit_single_moved {base : BitVec 64} {address : Nat} {t : Listing.Text} {w : Nat → Nat}
    (ok : Layout.movable address t = true) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    allFit [⟨base + BitVec.ofNat 64 address, t, w⟩] = true := by
  simp [allFit, Layout.fits_moved ok page low]

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
