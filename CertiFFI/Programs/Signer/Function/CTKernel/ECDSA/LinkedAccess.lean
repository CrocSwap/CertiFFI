/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedHmac

/-! The HMAC source buffers and destinations all live above its two frames. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open SHA.Hmac
variable {E : Env} {c : Inner.Call} {size : Nat}

def window (c : Inner.Call) (i : Nat) := c.sp - 3808#64 + BitVec.ofNat 64 i

theorem windowFar (sz : size = 96 ∨ size = 240) (i : Nat)
    (lo : 3808-size ≤ i) (hi : i < 4096) :
    Beyond (ref c size) (window c i) := by
  unfold Beyond stack ref Inner.Call.ref window
  dsimp only
  rw [show c.sp - 3808#64 + BitVec.ofNat 64 i -
      (c.sp - BitVec.ofNat 64 size - 304#64 - 304#64) =
      BitVec.ofNat 64 i - BitVec.ofNat 64 (3200-size) by
      rcases sz with rfl|rfl <;> bv_omega]
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem cancelBase (x a b : BitVec 64) : x + a - (x + b) = a - b := by
  rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm x b,← BitVec.add_assoc,
    BitVec.sub_add_cancel,BitVec.add_comm]
theorem access (p : Inner.Permissions E c) (sz : size = 96 ∨ size = 240)
    (d k m n : Nat) (dest : 3808 ≤ d ∧ d+32 ≤ 4096 ∧ d%4 = 0)
    (key : 3808 ≤ k ∧ k+32 ≤ 4096) (msg : 3808-size ≤ m ∧ m+n ≤ 4096) :
    Access E c.s₀ (ref c size) (window c d) (window c k) (window c m) n := by
  have r := readAt p.stack m n msg.2
  refine ⟨⟨?_,?_⟩,?_,?_,?_,r.normal,r.low⟩
  · intro i hi
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨p.stack.write (d + 8 * i) 8 (by omega),aligned4 p.stack (d + 8 * i) (by omega)⟩
  · intro i hi
    unfold stack ref Inner.Call.ref window
    dsimp only
    rw [show c.sp - BitVec.ofNat 64 size - 304#64 + BitVec.ofNat 64 i -
        (c.sp - 3808#64 + BitVec.ofNat 64 d) =
        BitVec.ofNat 64 (3504 - size + i) - BitVec.ofNat 64 d by
        rw [show c.sp - BitVec.ofNat 64 size - 304#64 =
          c.sp - 3808#64 + BitVec.ofNat 64 (3504-size) by
            rcases sz with rfl|rfl <;> bv_omega, BitVec.add_assoc, cancelBase, BitVec.ofNat_add]]
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact windowFar (c := c) sz (k + i.val) (by omega) (by omega)
  · have eq : stack (ref c size) + 72#64 = window c (3808-size-304+72) := by
      rcases sz with rfl|rfl <;> unfold stack ref Inner.Call.ref window <;> dsimp only <;> bv_omega
    rw [eq]
    exact copyAt p.stack k (3808-size-304+72) 32 key.2 (by omega) (by omega)
  · intro i hi
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact windowFar (c := c) sz (m + i) (by omega) (by omega)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
