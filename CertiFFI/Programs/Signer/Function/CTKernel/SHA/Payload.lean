/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Cursor
public import CertiFFI.Card.Walk.Counter

/-! Single-byte copy result shared by HMAC and the nonce generator. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

structure Payload (E : Env) (s₀ : State) (v : Walk.Bytes) (p q count : BitVec 64)
    (d : BitVec 8) (ok : Prop) (v' : Walk.Bytes) (p' q' count' : BitVec 64)
    (flags : BitVec 4) : Prop where
  access : ReadOK s₀ v p 1 d → WriteOK E s₀ q 1 → ok
  store : v' = put v q d
  source : p' = p + 1#64
  target : q' = q + 1#64
  counter : ∀ k : Nat, (count.setWidth 32).toNat = k+1 →
    count' = BitVec.ofNat 64 k ∧ condHolds 1#4 flags = (k != 0)

variable {E : Env} {s₀ : State} {src dst : BitVec 64} {n : Nat} {b : Bytes n}
  {v v' : Walk.Bytes} {p q count p' q' count' : BitVec 64} {ok : Prop} {flags : BitVec 4}

theorem Payload.advance (i : Fin n)
    (step : Payload E s₀ v p q count (byte b i).toBitVec ok v' p' q' count' flags)
    (h : Cursor src dst b 0 i.val v p q count) (a : Access E s₀ src dst n) :
    ok ∧ Cursor src dst b 0 (i.val+1) v' p' q' count' ∧
      condHolds 1#4 flags = (n-(i.val+1) != 0) := by
  obtain ⟨rd,wr⟩ := h.access a i.isLt
  obtain ⟨c,f⟩ := step.counter (n-(i.val+1)) (by have := h.remaining; omega)
  refine ⟨step.access rd wr, ?_, f⟩
  rw [step.store, step.source, step.target, c]
  simpa only [show (0 : UInt8).toBitVec = 0#8 by rfl, BitVec.xor_zero] using h.advance a i.isLt

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
end
