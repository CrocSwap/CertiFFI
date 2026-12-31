/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.AnywhereCalls
import CertiFFI.Card.Entry.CallSafety.JointClaimExitCall
/-! Exits of a file that Linux may load at any address. The function and the exit move by the same distance, so a branch that leads to the exit in the file leads to it at every load address:
  `callOutOK_shift`  for `Rest.leaveCall`
  `tailOK_shift`     for `Rest.leave`
  `outside_moved`    the exit lies outside the code, for the first part of `WorksJoint`
What is left to prove speaks of the addresses in the file, and Lean computes it. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.SignedCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

private theorem goal_shift {n : Nat} (base addr target : BitVec 64) (t : Listing.Text) (i : Nat) (imm : BitVec n) :
    decide (Table.destination (Layout.pc (base + addr) t i) imm = base + target) = decide (Table.destination (Layout.pc addr t i) imm = target) := by
  rw [pc_shift, destination_shift]
  exact decide_eq_decide.mpr ⟨bv64_add_left_cancel, fun h => congrArg (base + ·) h⟩

/-- A BL that leads to the exit in the file leads to it at every load address. -/
theorem callOutOK_shift (base addr target : BitVec 64) (t : Listing.Text) (i : Nat) :
    callOutOK (base + addr) t i (base + target) = callOutOK addr t i target := by
  unfold callOutOK
  congr 1
  cases t.op i <;> try rfl
  exact goal_shift ..

/-- The same for a plain jump. -/
theorem tailOK_shift (base addr target : BitVec 64) (t : Listing.Text) (i : Nat) :
    KnownCall.tailOK (base + addr) t i (base + target) = KnownCall.tailOK addr t i target := by
  unfold KnownCall.tailOK
  congr 1
  cases t.op i <;> try rfl
  exact goal_shift ..

/-- In the file: the function begins at `address`, and the exit `out` is none of its instructions. -/
def outsideFile (address : Nat) (t : Listing.Text) (out : Nat) : Bool :=
  decide (t.entry = 0 ∧ address + 4 * t.count ≤ 2^54 ∧ out < 2^54 ∧ (out < address ∨ address + 4 * t.count ≤ out))

/-- The distances are variables here on purpose: Lean would count a large number down. -/
theorem outside_moved {base : BitVec 64} {address out : Nat} {t : Listing.Text} (low : base.toNat < 2^54) (ok : outsideFile address t out = true) :
    Layout.outside (base + BitVec.ofNat 64 address) t (base + BitVec.ofNat 64 out) = true := by
  obtain ⟨entry, room, near, apart⟩ := of_decide_eq_true ok
  have at_ : ∀ c < 2^54 + 1, (base + BitVec.ofNat 64 c).toNat = base.toNat + c := by
    intro c h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Layout.outside
  simp only [show t.entry = 0#64 from entry, BitVec.add_zero, decide_eq_true_eq]
  rw [at_ address (by omega), at_ out (by omega)]
  omega
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
