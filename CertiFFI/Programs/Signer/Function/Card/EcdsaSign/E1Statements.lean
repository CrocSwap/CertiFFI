/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Contract.Loop
public import CertiFFI.Programs.Signer.Spec.Interface

/-!
# D2883 E1 Statements: `ecdsa_sign_inner` and `secp256k1_ecdsa_sign`

Claim-review-quality functional statements and callee-contract composition for the
E1 signing layer (`native/context.c:628-666`, pinned `d69f2a75` symbols
`__wrap_secp256k1_ecdsa_sign`, `secp256k1_ecdsa_sign`, `ecdsa_sign_inner`):

- Parameterized over E2 runtime/memory contracts (`callee-c2`) and E0 cryptographic
  callee contracts (`noncefp`, `secp_lean_ecdsa_attempt`, `secp_lean_ecdsa_verify_key`,
  `secp_lean_secret_verify`/`secret_object`/`context_view`).
- Carries D2874 public/secret input partitions and relational observation hooks so
  future constant-time and secrecy claims attach without modifying functional statements.
- Proves `ecdsa_sign_inner_of_callees` (via `CertiFFI.Card.Contract.RetryLoop.sound`)
  and `ecdsa_sign_of_callees` (composing FR0 post-sign self-verification).
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Contract
set_option autoImplicit false

/-- Exact-length byte buffer (`Bytes 32`, `Bytes 64`, `Bytes 65`, `Bytes 66`, `Bytes 200`). -/
abbrev Bytes (n : Nat) := { bs : ByteArray // bs.size = n }

/-- All-zero byte buffer of length `n`. -/
def zeroBytes (n : Nat) : Bytes n :=
  ⟨ByteArray.mk (Array.replicate n 0), by simp [ByteArray.size]⟩

/-- Constant-time byte mask (`output[i] = src[i] & (0u - ret)`). -/
def maskBytes {n : Nat} (keep : Bool) (src : Bytes n) : Bytes n :=
  if keep then src else zeroBytes n

/-- First 64 bytes of a 65-byte `ecdsa_sign_inner` output buffer (`r || s`). -/
def sig64Of65 (out : Bytes 65) : Bytes 64 :=
  ⟨out.val.extract 0 64, by
    have h := out.property
    simp [ByteArray.size_extract]
    omega⟩

/-- Tail 65 bytes of a 66-byte `secp_lean_ecdsa_attempt` result (`result[1..65]`). -/
def payload65Of66 (res : Bytes 66) : Bytes 65 :=
  ⟨res.val.extract 1 66, by
    have h := res.property
    simp [ByteArray.size_extract]
    omega⟩

/-! ## D2874 Public / Secret Partition -/

/-- Public inputs to `secp256k1_ecdsa_sign` / `ecdsa_sign_inner` (D2874).
The message hash, context validity, optional extra-data presence, nonce-function
choice, and retry counter are public; the 32-byte secret key and generated nonces
are secret. -/
structure SignPublic where
  msg32 : Bytes 32
  ctxBuilt : Bool
  hasNdata : Bool
  useDefaultNonce : Bool

/-- Secret input to `secp256k1_ecdsa_sign` / `ecdsa_sign_inner` (D2874). -/
structure SignSecret where
  seckey : Bytes 32

/-! ## Callee-Contract Boundaries (E0 + E2) -/

/-- Pure mathematical specification hook for valid secret keys, valid attempt outputs,
and FR0 self-verification (instantiated by `libsecp256k1-lean` ECDSA proofs). -/
structure EcdsaSpec where
  secretValid : Bytes 32 → Bool
  attemptValid : Bytes 200 → Bytes 32 → Bytes 32 → Bytes 32 → Bytes 65 → Prop
  verifyKeyOk : Bytes 32 → Bytes 32 → Bytes 64 → Bool
  /-- FR0 soundness: `verifyKeyOk` passing implies the signature is cryptographically valid. -/
  verifySound : Bytes 32 → Bytes 32 → Bytes 64 → Prop
  verifyKey_sound : ∀ sk msg sig, verifyKeyOk sk msg sig = true → verifySound sk msg sig

/-- Callee contract for `noncefp(nonce, message, secret, NULL, ndata, counter)`
(`blr x26` in `ecdsa_sign_inner`, instantiated by `nonce_rfc6979` under option B). -/
structure NonceCalleeContract (σ Obs : Type) (frame : FrameRel σ) where
  step : Bytes 32 → Bytes 32 → Option (Bytes 32) → UInt32 → σ → σ → Option (Bytes 32) → Obs → Prop
  frameKept : ∀ msg sk nd c s t out o, step msg sk nd c s t out o → frame.rel s t
  /-- Functional spec of the nonce generator when it succeeds (returns `1` + 32-byte nonce). -/
  spec : Bytes 32 → Bytes 32 → Option (Bytes 32) → UInt32 → Bytes 32 → Prop
  sound : ∀ msg sk nd c s t nonce o,
    step msg sk nd c s t (some nonce) o → spec msg sk nd c nonce

/-- Callee contract for `secp_lean_ecdsa_attempt(view, key, msg32, nonce)` + `copy_result(..., 66)`. -/
structure AttemptCalleeContract (σ Obs : Type) (frame : FrameRel σ) (es : EcdsaSpec) where
  step : Bytes 200 → Bytes 32 → Bytes 32 → Bytes 32 → σ → σ → Option (Bytes 66) → Obs → Prop
  frameKept : ∀ ctx sk msg nonce s t res o, step ctx sk msg nonce s t res o → frame.rel s t
  sound : ∀ ctx sk msg nonce s t res o,
    step ctx sk msg nonce s t (some res) o →
    res.val.get! 0 ≠ 0 →
    es.attemptValid ctx sk msg nonce (payload65Of66 res)

/-- Callee contract for `secp_lean_ecdsa_verify_key(key, msg32, sig64)` (FR0 check in `secp256k1_ecdsa_sign`). -/
structure VerifyKeyCalleeContract (σ Obs : Type) (frame : FrameRel σ) (es : EcdsaSpec) where
  step : Bytes 32 → Bytes 32 → Bytes 64 → σ → σ → Bool → Obs → Prop
  frameKept : ∀ sk msg sig s t ok o, step sk msg sig s t ok o → frame.rel s t
  sound : ∀ sk msg sig s t ok o,
    step sk msg sig s t ok o → ok = es.verifyKeyOk sk msg sig

/-- Callee contract for `clear_bytes` / stack-secret zeroing epilogue:
transitions the state from `s` to `t`, preserves `frame`, and establishes a
concrete state-level clearing predicate `cleared t` (MED-1: constrains `t : σ`
rather than a tautological `Bool` flag). -/
structure ClearCalleeContract (σ : Type) (frame : FrameRel σ) (cleared : σ → Prop) where
  step : σ → σ → Prop
  frameKept : ∀ s t, step s t → frame.rel s t
  establishes : ∀ s t, step s t → cleared t

/-! ## `ecdsa_sign_inner` Retry Loop Invariant and Contract -/

/-- Outcome of the `for (;; ++counter)` retry loop inside `ecdsa_sign_inner`. -/
inductive InnerLoopExit where
  | nonceFailed
  | attemptCopyFailed
  | succeeded (nonce : Bytes 32) (res : Bytes 66)

/-- Combined value outcome of `ecdsa_sign_inner` after `ret &= valid` and masking. -/
structure InnerOutcome where
  ret : Bool
  output : Bytes 65

/-- Single attempt of `ecdsa_sign_inner`'s retry loop at public counter `c : UInt32`,
combining `noncefp` and `secp_lean_ecdsa_attempt` + `copy_result`. -/
inductive InnerAttempt {σ Obs : Type} {frame : FrameRel σ} {es : EcdsaSpec}
    (nc : NonceCalleeContract σ Obs frame)
    (ac : AttemptCalleeContract σ Obs frame es)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32)) :
    UInt32 → σ → σ → Option InnerLoopExit → (Obs × Option Obs) → Prop where
  | nonceFail {c s t o₁} :
      nc.step msg sk nd c s t none o₁ →
      InnerAttempt nc ac ctx msg sk nd c s t (some .nonceFailed) (o₁, none)
  | copyFail {c s mid t nonce o₁ o₂} :
      nc.step msg sk nd c s mid (some nonce) o₁ →
      ac.step ctx sk msg nonce mid t none o₂ →
      InnerAttempt nc ac ctx msg sk nd c s t (some .attemptCopyFailed) (o₁, some o₂)
  | retry {c s mid t nonce res o₁ o₂} :
      nc.step msg sk nd c s mid (some nonce) o₁ →
      ac.step ctx sk msg nonce mid t (some res) o₂ →
      res.val.get! 0 = 0 →
      InnerAttempt nc ac ctx msg sk nd c s t none (o₁, some o₂)
  | ok {c s mid t nonce res o₁ o₂} :
      nc.step msg sk nd c s mid (some nonce) o₁ →
      ac.step ctx sk msg nonce mid t (some res) o₂ →
      res.val.get! 0 ≠ 0 →
      InnerAttempt nc ac ctx msg sk nd c s t (some (.succeeded nonce res)) (o₁, some o₂)

/-- `RetryLoop.Spec` for `ecdsa_sign_inner`'s retry loop over callee contracts. -/
def innerRetrySpec {σ Obs : Type} {frame : FrameRel σ} {es : EcdsaSpec}
    (nc : NonceCalleeContract σ Obs frame)
    (ac : AttemptCalleeContract σ Obs frame es)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32)) :
    RetryLoop.Spec σ InnerLoopExit (Obs × Option Obs) where
  inv _ _ := True
  attempt := InnerAttempt nc ac ctx msg sk nd
  frame := frame
  post c _ exit :=
    match exit with
    | .nonceFailed => True
    | .attemptCopyFailed => True
    | .succeeded nonce res =>
        nc.spec msg sk nd c nonce ∧
        res.val.get! 0 ≠ 0 ∧
        es.attemptValid ctx sk msg nonce (payload65Of66 res)
  retryPreserves c s t o _ h := by
    cases h with
    | retry hnc hac _ =>
      exact ⟨trivial, frame.trans (nc.frameKept _ _ _ _ _ _ _ _ hnc)
        (ac.frameKept _ _ _ _ _ _ _ _ hac)⟩
  exitPost c s t r o _ h := by
    cases h with
    | nonceFail hnc =>
      exact ⟨trivial, nc.frameKept _ _ _ _ _ _ _ _ hnc⟩
    | copyFail hnc hac =>
      exact ⟨trivial, frame.trans (nc.frameKept _ _ _ _ _ _ _ _ hnc)
        (ac.frameKept _ _ _ _ _ _ _ _ hac)⟩
    | ok hnc hac hnz =>
      exact ⟨⟨nc.sound _ _ _ _ _ _ _ _ hnc, hnz, ac.sound _ _ _ _ _ _ _ _ hac hnz⟩,
        frame.trans (nc.frameKept _ _ _ _ _ _ _ _ hnc)
          (ac.frameKept _ _ _ _ _ _ _ _ hac)⟩

/-- Epilogue value of `ecdsa_sign_inner`: `ret &= valid` and constant-time 65-byte masking. -/
def innerEpilogue (valid : Bool) (exit : InnerLoopExit) : InnerOutcome :=
  match exit with
  | .nonceFailed => ⟨false, zeroBytes 65⟩
  | .attemptCopyFailed => ⟨false, zeroBytes 65⟩
  | .succeeded _ res =>
      let keep := valid
      ⟨keep, maskBytes keep (payload65Of66 res)⟩

/-- Claim-review contract for `ecdsa_sign_inner`:
- When `ret = true`: the secret key is valid (`es.secretValid sk = true`), there exists
  a winning nonce at counter `c = UInt32.ofNat k` satisfying `nc.spec`, and `output`
  satisfies `es.attemptValid`.
- When `ret = false`: `output` is all-zero (`zeroBytes 65`).
- In all cases: the final state `t : σ` satisfies the state-level clearing predicate
  `cleared t` and `frame.rel s t` holds. -/
def EcdsaSignInnerContract {σ Obs : Type} {frame : FrameRel σ} (es : EcdsaSpec)
    (nc : NonceCalleeContract σ Obs frame) (cleared : σ → Prop)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32))
    (k : Nat) (s t : σ) (out : InnerOutcome) : Prop :=
  frame.rel s t ∧
  cleared t ∧
  (out.ret = true →
    es.secretValid sk = true ∧
    ∃ nonce, nc.spec msg sk nd (UInt32.ofNat k) nonce ∧
      es.attemptValid ctx sk msg nonce out.output) ∧
  (out.ret = false → out.output = zeroBytes 65)

/-- Composition theorem for `ecdsa_sign_inner`: any terminating retry-loop run over
callees satisfying `nc` and `ac`, followed by `innerEpilogue` and a stack-clearing
epilogue `cc`, satisfies `EcdsaSignInnerContract`. -/
theorem ecdsa_sign_inner_of_callees {σ Obs : Type} {frame : FrameRel σ} {es : EcdsaSpec}
    {cleared : σ → Prop}
    (nc : NonceCalleeContract σ Obs frame)
    (ac : AttemptCalleeContract σ Obs frame es)
    (cc : ClearCalleeContract σ frame cleared)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32))
    {k : Nat} {s mid t : σ} {exit : InnerLoopExit} {os : List (Obs × Option Obs)}
    (hrun : RetryLoop.Run (innerRetrySpec nc ac ctx msg sk nd) 0 k s mid exit os)
    (hclr : cc.step mid t) :
    EcdsaSignInnerContract es nc cleared ctx msg sk nd k s t
      (innerEpilogue (es.secretValid sk) exit) := by
  have ⟨hpost, hfr1⟩ := RetryLoop.sound (spec := innerRetrySpec nc ac ctx msg sk nd) trivial hrun
  have hfr2 := cc.frameKept mid t hclr
  have hcl := cc.establishes mid t hclr
  refine ⟨frame.trans hfr1 hfr2, hcl, ?_, ?_⟩
  · intro hret
    cases exit with
    | nonceFailed => cases hret
    | attemptCopyFailed => cases hret
    | succeeded nonce res =>
      simp only [innerEpilogue] at hret ⊢
      have hv : es.secretValid sk = true := hret
      simp only [hv, maskBytes, ↓reduceIte]
      have hpost' : nc.spec msg sk nd (UInt32.ofNat k) nonce ∧
          res.val.get! 0 ≠ 0 ∧ es.attemptValid ctx sk msg nonce (payload65Of66 res) := by
        simpa [innerRetrySpec] using hpost
      exact ⟨trivial, nonce, hpost'.1, hpost'.2.2⟩
  · intro hret
    cases exit with
    | nonceFailed => rfl
    | attemptCopyFailed => rfl
    | succeeded nonce res =>
      simp only [innerEpilogue] at hret ⊢
      simp [hret, maskBytes]

/-! ## `secp256k1_ecdsa_sign` Top-Level E1 Contract (with FR0 Self-Verification) -/

/-- Final value outcome of `secp256k1_ecdsa_sign`. -/
structure SignOutcome where
  ret : Bool
  sig : Bytes 64

/-- Claim-review contract for `secp256k1_ecdsa_sign` (FR0 + frame + zero-on-failure + state clearing):
- If `ret = true`: secret key is valid, the 64-byte signature is FR0-verified
  (`es.verifySound sk msg sig`), and it came from a valid attempt with a nonce satisfying `nc.spec`.
- If `ret = false`: `sig` is all-zero (`zeroBytes 64`).
- In all cases: the final state `t : σ` satisfies `cleared t` and `frame.rel s t` holds. -/
def EcdsaSignContract {σ Obs : Type} {frame : FrameRel σ} (es : EcdsaSpec)
    (nc : NonceCalleeContract σ Obs frame) (cleared : σ → Prop)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32))
    (k : Nat) (s t : σ) (out : SignOutcome) : Prop :=
  frame.rel s t ∧
  cleared t ∧
  (out.ret = true →
    es.secretValid sk = true ∧
    es.verifySound sk msg out.sig ∧
    ∃ nonce out65, sig64Of65 out65 = out.sig ∧
      nc.spec msg sk nd (UInt32.ofNat k) nonce ∧
      es.attemptValid ctx sk msg nonce out65) ∧
  (out.ret = false → out.sig = zeroBytes 64)

/-- Composition theorem for `secp256k1_ecdsa_sign`: composing `ecdsa_sign_inner`,
FR0 post-sign self-verification (`vc`), and final stack clearing (`ccSign`) yields
`EcdsaSignContract`. -/
theorem ecdsa_sign_of_callees {σ Obs : Type} {frame : FrameRel σ} {es : EcdsaSpec}
    {innerCleared signCleared : σ → Prop}
    (nc : NonceCalleeContract σ Obs frame)
    (ac : AttemptCalleeContract σ Obs frame es)
    (ccInner : ClearCalleeContract σ frame innerCleared)
    (vc : VerifyKeyCalleeContract σ Obs frame es)
    (ccSign : ClearCalleeContract σ frame signCleared)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32))
    {k : Nat} {s s1 s2 s3 t : σ} {exit : InnerLoopExit} {os : List (Obs × Option Obs)}
    {vok : Bool} {ov : Obs}
    (hinner : RetryLoop.Run (innerRetrySpec nc ac ctx msg sk nd) 0 k s s1 exit os)
    (hclrInner : ccInner.step s1 s2)
    (hver :
      let io := innerEpilogue (es.secretValid sk) exit
      (io.ret = true → vc.step sk msg (sig64Of65 io.output) s2 s3 vok ov) ∧
      (io.ret = false → s3 = s2 ∧ vok = false))
    (hclrSign : ccSign.step s3 t) :
    let io := innerEpilogue (es.secretValid sk) exit
    let finalRet := io.ret && vok
    let finalSig := maskBytes finalRet (sig64Of65 io.output)
    EcdsaSignContract es nc signCleared ctx msg sk nd k s t ⟨finalRet, finalSig⟩ := by
  intro io finalRet finalSig
  have ⟨hfr1, _, hok1, _⟩ := ecdsa_sign_inner_of_callees nc ac ccInner ctx msg sk nd hinner hclrInner
  have hfrClr := ccSign.frameKept s3 t hclrSign
  have hclSign := ccSign.establishes s3 t hclrSign
  cases hio : io.ret with
  | false =>
    have ⟨hs3, hv⟩ := hver.2 hio
    subst hs3
    refine ⟨frame.trans hfr1 hfrClr, hclSign, ?_, ?_⟩
    · intro h; simp [finalRet, hio] at h
    · intro _; simp [finalSig, finalRet, hio, maskBytes]
  | true =>
    have hstep := hver.1 hio
    have hfr2 := vc.frameKept _ _ _ _ _ _ _ hstep
    have hveq := vc.sound _ _ _ _ _ _ _ hstep
    refine ⟨frame.trans (frame.trans hfr1 hfr2) hfrClr, hclSign, ?_, ?_⟩
    · intro hret
      have hvtrue : vok = true := by simpa [finalRet, hio] using hret
      have hvsound : es.verifySound sk msg (sig64Of65 io.output) :=
        es.verifyKey_sound sk msg (sig64Of65 io.output) (by rw [← hveq, hvtrue])
      have ⟨hsk, nonce, hnspec, hatt⟩ := hok1 hio
      have hsig : finalSig = sig64Of65 io.output := by simp [finalSig, finalRet, hio, hvtrue, maskBytes]
      exact ⟨hsk, by simpa [hsig] using hvsound, nonce, io.output, hsig.symm, hnspec, hatt⟩
    · intro hret
      have hf : finalRet = false := hret
      simp [finalSig, hf, maskBytes]

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign
end
