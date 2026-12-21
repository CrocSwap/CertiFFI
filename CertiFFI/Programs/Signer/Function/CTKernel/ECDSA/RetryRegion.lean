/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Bodies

/-! Retry region through return. The three BL sites are discharged by
the RFC6979 implementation and the two pre-RET ECDSA body contracts.
Both the successful and exhausted exits use the same epilogue. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Card Walk.OpStep
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

variable {E : Env} {base : BitVec 64} {c : Call} {tab : Table}

theorem retryRegion (im : Image E base) (a : Start E c) (p : Permissions E c)
    (s : NextSite E base c tab) (l : Links E base) (bodies : Bodies E base c) :
    Contract E (pcAt base 28) (pcAt base 122)
      (holds c.s₀ (Round c 0)) (holds c.s₀ (Exit c)) :=
  loop im a s (composed im p l bodies)

theorem retryReturn {w : BitVec 32} (im : Image E base) (a : Start E c) (p : Permissions E c)
    (s : NextSite E base c tab) (l : Links E base) (bodies : Bodies E base c)
    (ret : E.code (pcAt base 128) (Gen.CtEcdsaSignInner.words 128))
    (next : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2^55) :
    Contract E (pcAt base 28) c.init.g[30] (holds c.s₀ (Round c 0)) (holds c.s₀ (Post c)) :=
  Contract.seq (retryRegion im a p s l bodies) (resume im p.slots.stack ret next low)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
