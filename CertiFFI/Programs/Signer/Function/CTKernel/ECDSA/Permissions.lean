/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPre
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPre

/-! Take a single stack budget at entry. Slice it into the 288-byte
frame and the 3808-byte nested window, including byte writes crossing
slot boundaries. Access facts here are independent of the retry index. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.CalleeFrame
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Readable (s : State) (p : BitVec 64) (n : Nat) : Prop where
  normal : SHA.Compression.Normal s p n
  low : p.toNat + n ≤ 2 ^ 55

structure Permissions (E : Env) (c : Call) : Prop where
  stack : ByteBudget E c.s₀ (c.sp - 3808#64) 4096
  key : Readable c.s₀ c.init.g[1] 32
  msg : Readable c.s₀ c.init.g[2] 32
  data : c.a.nd.isSome → Readable c.s₀ c.init.g[3] 32

variable {E : Env} {c : Call} {v : StateSnap}

theorem Permissions.nested (h : Permissions E c) :
    ByteBudget E c.s₀ (c.sp - 3808#64) 3808 := by
  simpa only [Nat.mul_zero,BitVec.add_zero] using
    h.stack.slice 0 3808 (by decide)

theorem Permissions.locals (h : Permissions E c) : ByteBudget E c.s₀ c.sp 288 := by
  have sub := h.stack.slice 238 288 (by decide)
  rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16 * 238) = c.sp by bv_omega] at sub
  exact sub

theorem Permissions.aligned (h : Permissions E c) : c.sp.toNat % 16 = 0 := by
  have ha := h.locals.alignBot
  unfold Mem.Store.isAligned at ha
  exact beq_iff_eq.mp ha

theorem Permissions.slots (h : Permissions E c) : Slots E c.s₀ c.sp := by
  have own := h.locals
  refine ⟨?_,?_,own.normal,own.low⟩
  · intro _
    simpa using own.alignBits 0 (by decide)
  · intro i hi
    refine ⟨own.write i 16 (by omega),?_⟩
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact own.align8_at 26
    · exact own.align8_at 28
    · exact own.align8_at 30
    · exact own.align8_at 32
    · exact own.align8_at 34

theorem Permissions.localRead (h : Permissions E c) (i n : Nat) (fit : i+n ≤ 288) :
    Readable c.s₀ (c.sp + BitVec.ofNat 64 i) n := by
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.locals.normal _ (by omega)
  · have := h.locals.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

structure AttemptAccess (E : Env) (s : State) (v : StateSnap) : Prop where
  stack : ByteBudget E s (v.sp - 3808#64) 3808
  dst : WriteNormalOK E s v.g[0] 66
  key : Readable s v.g[1] 32
  msg : Readable s v.g[2] 32
  nonce : Readable s v.g[3] 32
  dstByte : ∀ j, j < 66 → WriteOK E s (v.g[0] + BitVec.ofNat 64 j) 1

structure VerifyAccess (E : Env) (s : State) (v : StateSnap) : Prop where
  stack : ByteBudget E s (v.sp - 3808#64) 3808
  key : Readable s v.g[0] 32
  msg : Readable s v.g[1] 32
  sig : Readable s v.g[2] 64

theorem Permissions.attempt {b : Bytes 32} (h : Permissions E c) (a : AttemptArgs c b v) :
    AttemptAccess E c.s₀ v := by
  constructor
  · rw [a.sp]; exact h.nested
  · rw [a.dst]; exact h.locals.write 4 66 (by decide)
  · rw [a.key]; exact h.key
  · rw [a.msg]; exact h.msg
  · rw [a.src]; exact h.localRead 72 32 (by decide)
  · intro j hj
    rw [a.dst,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.locals.write (4+j) 1 (by omega)).toWriteOK

theorem Permissions.verify {sig : Bytes 64} (h : Permissions E c) (a : VerifyArgs c sig v) :
    VerifyAccess E c.s₀ v := by
  constructor
  · rw [a.sp]; exact h.nested
  · rw [a.key]; exact h.key
  · rw [a.msg]; exact h.msg
  · rw [a.ptr]; exact h.localRead 5 64 (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
