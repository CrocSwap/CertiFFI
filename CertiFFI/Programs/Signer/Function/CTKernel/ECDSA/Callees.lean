/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SnapshotCall
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Values

/-! Boundaries at the two ECDSA calls in the retry loop. Arguments and
results refer to the actual ABI locations. The depth is the part of the
4096-byte inner stack below the caller's 288-byte frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

def beyond (sp q : BitVec 64) : Prop := 3808 ≤ (q - (sp - 3808#64)).toNat

structure Restored (t u : StateSnap) : Prop where
  sp : u.sp = t.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]

structure AttemptPost (es : EcdsaSpec) (a : Inputs) (nonce : Bytes 32)
    (t u : StateSnap) : Prop extends Restored t u where
  frame : ∀ q, beyond t.sp q → 66 ≤ (q - t.g[0]).toNat → u.V q = t.V q
  result : ∃ res : Bytes 66, SHA.Buffer u.V t.g[0] res ∧
    (res.val.get! 0 = 1 → es.attemptValid a.ctx a.sk a.msg nonce (payload65Of66 res))

structure VerifyPost (es : EcdsaSpec) (a : Inputs) (sig : Bytes 64)
    (t u : StateSnap) : Prop extends Restored t u where
  frame : ∀ q, beyond t.sp q → u.V q = t.V q
  result : u.g[0] = if es.verifyKeyOk a.sk a.msg sig then 1#64 else 0#64

def AttemptCall (E : Env) (pc : BitVec 64) (s₀ : State) (es : EcdsaSpec)
    (a : Inputs) (nonce : Bytes 32) (t : StateSnap) : Prop :=
  Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ (AttemptPost es a nonce t))

def VerifyCall (E : Env) (pc : BitVec 64) (s₀ : State) (es : EcdsaSpec)
    (a : Inputs) (sig : Bytes 64) (t : StateSnap) : Prop :=
  Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ (VerifyPost es a sig t))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
