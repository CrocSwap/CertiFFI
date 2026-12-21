/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedAccess

/-! RFC6979 byte buffers, including external key and optional additional data. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {E : Env} {c : Inner.Call} {size : Nat}

theorem externalCopy (p : Inner.Permissions E c) (q : BitVec 64) (j : Nat)
    (r : Inner.Readable c.s₀ q 32) (sep : ∀ i, i < 32 → c.outside (q + BitVec.ofNat 64 i))
    (fit : j+32 ≤ 4096) : Copy.Access E c.s₀ q (window c j) 32 := by
  refine ⟨r.low,r.normal,?_,?_⟩
  · intro i hi
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (p.stack.write _ 1 (by omega)).1
  · intro a b _ eq
    have h := sep b.val b.isLt
    rw [eq] at h
    unfold Inner.Call.outside window Inner.Call.sp at h
    rw [show c.init.sp - 288#64 - 3808#64 = c.init.sp - 4096#64 by bv_omega,
      BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel,
      BitVec.toNat_ofNat] at h
    omega

theorem vPtr : window c 3948 = c.drbg := by unfold window Inner.Call.drbg; bv_omega
theorem kPtr : window c 3980 = c.drbg + 32#64 := by unfold window Inner.Call.drbg; bv_omega

theorem generate (p : Inner.Permissions E c) (sz : size = 96 ∨ size = 240) :
    Hmac.Access E c.s₀ (ref c size) c.drbg (c.drbg + 32#64) c.drbg 32 := by
  rw [← kPtr,← vPtr]
  exact access p sz 3948 3980 3948 32 (by decide) (by decide) (by omega)

theorem initUpdate (p : Inner.Permissions E c) :
    Hmac.Access E c.s₀ (c.ref 240#64) (c.drbg + 32#64) (c.drbg + 32#64)
      (c.sp - 240#64 + 47#64) (if c.a.nd.isSome then 129 else 97) := by
  rw [← kPtr,show c.sp - 240#64 + 47#64 = window c 3615 by unfold window; bv_omega]
  exact access p (size := 240) (Or.inr rfl) 3980 3980 3615
    (if c.a.nd.isSome then 129 else 97) (by decide) (by decide) (by split <;> decide)

theorem nextUpdate (p : Inner.Permissions E c) :
    Hmac.Access E c.s₀ (c.ref 96#64) (c.drbg + 32#64) (c.drbg + 32#64)
      (c.sp - 96#64 + 15#64) 33 := by
  rw [← kPtr,show c.sp - 96#64 + 15#64 = window c 3727 by unfold window; bv_omega]
  exact access p (size := 96) (Or.inl rfl) 3980 3980 3727 33 (by decide) (by decide) (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
