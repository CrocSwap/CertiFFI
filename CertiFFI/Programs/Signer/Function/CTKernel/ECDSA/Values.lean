/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Adapter

/-! Functional interface between the kernel retry loop and E1. The kernel
checks the key before generating a nonce and verifies inside the success
branch. Its failure paths all return the same 65 zero bytes. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Contract
set_option autoImplicit false

structure Inputs where
  ctx : Bytes 200
  sk : Bytes 32
  msg : Bytes 32
  nd : Option (Bytes 32)

def Inputs.state (a : Inputs) (i : Nat) :=
  Drbg.advance (Drbg.start (Drbg.seed a.msg a.sk a.nd none)) i

def Inputs.nonce (a : Inputs) (i : Nat) := (Drbg.next (a.state i)).1

theorem Inputs.advance (a : Inputs) (i : Nat) :
    (Drbg.next (a.state i)).2 = a.state (i+1) := rfl

theorem Inputs.index (a : Inputs) {i : Nat} (hi : i < 256) :
    a.nonce i = Drbg.model.rfcNonce a.msg a.sk (UInt32.ofNat i) a.nd none := by
  rw [Drbg.candidate, show (UInt32.ofNat i).toNat = i % 4294967296 from rfl, Nat.mod_eq_of_lt (by change i < 4294967296; omega)]
  rfl

/-- Success retains both the actual candidate and its index. E1 specifies
no nonce on failure, including the invalid-key path with no iterations. -/
inductive Finish (es : EcdsaSpec) (a : Inputs) : BitVec 64 → Bytes 65 → Prop
  | failed : Finish es a 0#64 (zeroBytes 65)
  | signed (i : Nat) (hi : i < 256) (out : Bytes 65)
      (key : es.secretValid a.sk = true)
      (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) out)
      (verified : es.verifyKeyOk a.sk a.msg (sig64Of65 out) = true) :
      Finish es a 1#64 out

variable {es : EcdsaSpec} {a : Inputs} {ret : BitVec 64} {out : Bytes 65}

theorem Finish.masked {i : Nat} (hi : i < 256)
    (key : es.secretValid a.sk = true)
    (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) out) :
    let ok := es.verifyKeyOk a.sk a.msg (sig64Of65 out)
    Finish es a (if ok then 1#64 else 0#64) (maskBytes ok out) := by
  dsimp only
  cases h : es.verifyKeyOk a.sk a.msg (sig64Of65 out) with
  | false => exact .failed
  | true => exact .signed i hi out key attempt h

theorem Finish.bit (h : Finish es a ret out) : ret = 0#64 ∨ ret = 1#64 := by
  cases h with
  | failed => exact .inl rfl
  | signed => exact .inr rfl

theorem Finish.zero (h : Finish es a ret out) (hz : ret = 0#64) : out = zeroBytes 65 := by
  cases h with
  | failed => rfl
  | signed => contradiction

set_option maxRecDepth 8192 in
theorem Finish.e1 {σ Obs : Type} {frame : FrameRel σ} {s t : σ} {clear : σ → Prop}
    (h : Finish es a ret out) (nc : NonceCalleeContract σ Obs frame)
    (spec : ∀ i : Nat, i < 256 → nc.spec a.msg a.sk a.nd (UInt32.ofNat i)
      (Drbg.model.rfcNonce a.msg a.sk (UInt32.ofNat i) a.nd none))
    (kept : frame.rel s t) (cleared : clear t) :
    ∃ i : Nat, i < 256 ∧ EcdsaSignContract es nc clear a.ctx a.msg a.sk a.nd i s t
      ⟨ret == 1#64, sig64Of65 out⟩ := by
  cases h with
  | failed =>
    refine ⟨0, by decide, kept, cleared, ?_, ?_⟩
    · intro impossible; contradiction
    · intro _; rfl
  | signed i hi b key attempt verified =>
    refine ⟨i, hi, kept, cleared, fun _ =>
      ⟨key, es.verifyKey_sound _ _ _ verified, a.nonce i, out, rfl, ?_, attempt⟩, ?_⟩
    · rw [a.index hi]; exact spec i hi
    · intro impossible; contradiction

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
