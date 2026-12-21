/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Contract.Loop
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.E1Statements

/-!
# D2883 Option-B Nonce Path Statements (13 Functions: RFC6979 + SHA-256 + HMAC)

Claim-review-quality bottom-up callee-contract statements for all 13 pure-scalar
ARM64 functions in pinned image `d69f2a75` implementing Option B (D2878):

1. `Secp256k1_SHA256_State_toBytes` (93 insns)
2. `Secp256k1_SHA256_compress` (1983 insns)
3. `Secp256k1_SHA256_hash_spec__0` (4173 insns, full-block `IndexLoop`)
4. `Secp256k1_SHA256_hash_spec__1` (79 insns, padding `IndexLoop`)
5. `Secp256k1_SHA256_hash` (3415 insns)
6. `Secp256k1_SHA256_hmac_spec__0` (155 insns, 64-byte ipad/opad `IndexLoop`)
7. `Secp256k1_SHA256_hmac` (162 insns)
8. `Secp256k1_RFC6979_start` (243 insns)
9. `Secp256k1_RFC6979_next` (215 insns)
10. `Secp256k1_RFC6979_nonceLoop` (90 insns, `RetryLoop`)
11. `Secp256k1_RFC6979_nonce` (984 insns)
12. `secp_lean_nonce_rfc6979` (151 insns, Lean FFI export)
13. `nonce_rfc6979` (156 insns, C wrapper `native/context.c:619-625`)

Carries D2874 public/secret partitions (lengths, `counter`, `retry`, `mode` public;
`key`, `k`, `v`, output nonce secret) and proves `nonceRfc6979_as_nonceCallee` and
`ecdsa_sign_optionB_of_callees` plugging Option B directly into E1's `ecdsa_sign_inner`
and `secp256k1_ecdsa_sign` contracts.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Contract
set_option autoImplicit false

/-! ## Pure Specification Types for SHA-256, HMAC-SHA256, and RFC6979 -/

/-- Eight 32-bit SHA-256 chaining words (`Secp256k1.SHA256.State`). -/
structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving BEq, Repr

/-- RFC6979 HMAC-DRBG state (`Secp256k1.RFC6979.State`).
D2874 partition: `retry` is public protocol state; `k` and `v` are secret. -/
structure Rfc6979State where
  k : Bytes 32
  v : Bytes 32
  retry : Bool

/-- Pure mathematical specification bundle for the 13-function SHA-256 / HMAC / RFC6979 stack,
matching `Secp256k1/SHA256Core.lean` and `Secp256k1/Hash.lean`. -/
structure Rfc6979Spec where
  shaInitial : Sha256State
  stateToBytes : Sha256State → Bytes 32
  compress : Sha256State → Bytes 64 → Sha256State
  sha256 : ByteArray → Bytes 32
  hmac : ByteArray → ByteArray → Bytes 32
  reduceMsg : Bytes 32 → Bytes 32
  rfcStart : ByteArray → Rfc6979State
  rfcNext : Rfc6979State → Bytes 32 × Rfc6979State
  rfcNonceLoop : Rfc6979State → UInt32 → UInt32 → Bytes 32
  rfcNonce : Bytes 32 → Bytes 32 → UInt32 → Option (Bytes 32) → Option (Bytes 16) → Bytes 32
  /-- Consistency of `rfcNonce` with `rfcStart` and `rfcNonceLoop` (matching `Hash.lean:77-84`). -/
  rfcNonce_eq : ∀ msg key counter data alg,
    let extra : ByteArray := match data with | none => ByteArray.empty | some b => b.val
    let domain : ByteArray := match alg with | none => ByteArray.empty | some b => b.val
    rfcNonce msg key counter data alg =
      rfcNonceLoop (rfcStart (key.val ++ (reduceMsg msg).val ++ extra ++ domain)) counter 0

/-! ## Layer 1: SHA-256 Contracts (Functions 1–5) -/

/-- Fn 1: `Secp256k1_SHA256_State_toBytes` (93 insns). -/
structure StateToBytesContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Sha256State → σ → σ → Bytes 32 → Obs → Prop
  frameKept : ∀ st s t out o, step st s t out o → frame.rel s t
  sound : ∀ st s t out o, step st s t out o → out = rs.stateToBytes st

/-- Fn 2: `Secp256k1_SHA256_compress` (1983 insns). -/
structure CompressContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Sha256State → Bytes 64 → σ → σ → Sha256State → Obs → Prop
  frameKept : ∀ st blk s t st' o, step st blk s t st' o → frame.rel s t
  sound : ∀ st blk s t st' o, step st blk s t st' o → st' = rs.compress st blk

/-- Fn 3: `Secp256k1_SHA256_hash_spec__0` (4173 insns — full 64-byte block `IndexLoop`). -/
structure HashFullBlocksContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  blockAt : ByteArray → Nat → Bytes 64
  stepBlock : ByteArray → Nat → (Sha256State × σ) → (Sha256State × σ) → Obs → Prop
  frameKept : ∀ msg i st₁ s₁ st₂ s₂ o, stepBlock msg i (st₁, s₁) (st₂, s₂) o → frame.rel s₁ s₂
  sound : ∀ msg i st₁ s₁ st₂ s₂ o,
    stepBlock msg i (st₁, s₁) (st₂, s₂) o → st₂ = rs.compress st₁ (blockAt msg i)

/-- Fn 4: `Secp256k1_SHA256_hash_spec__1` (79 insns — zero-padding `IndexLoop`). -/
structure HashPadLoopContract (σ Obs : Type) (frame : FrameRel σ) where
  stepPad : Nat → (ByteArray × σ) → (ByteArray × σ) → Obs → Prop
  frameKept : ∀ i b₁ s₁ b₂ s₂ o, stepPad i (b₁, s₁) (b₂, s₂) o → frame.rel s₁ s₂
  sound : ∀ i b₁ s₁ b₂ s₂ o, stepPad i (b₁, s₁) (b₂, s₂) o → b₂ = b₁.push 0

/-- Fn 5: `Secp256k1_SHA256_hash` (3415 insns).
D2874: `msg.size` is public; message bytes are secret. -/
structure Sha256HashContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : ByteArray → σ → σ → Bytes 32 → Obs → Prop
  frameKept : ∀ msg s t out o, msg.size < 2 ^ 61 → step msg s t out o → frame.rel s t
  sound : ∀ msg s t out o, msg.size < 2 ^ 61 → step msg s t out o → out = rs.sha256 msg

/-! ## Layer 2: HMAC-SHA256 Contracts (Functions 6–7) -/

/-- Fn 6: `Secp256k1_SHA256_hmac_spec__0` (155 insns — 64-byte ipad/opad `IndexLoop`). -/
structure HmacPadLoopContract (σ Obs : Type) (frame : FrameRel σ) where
  stepByte : ByteArray → Nat → (ByteArray × ByteArray × σ) → (ByteArray × ByteArray × σ) → Obs → Prop
  frameKept : ∀ key i inn₁ out₁ s₁ inn₂ out₂ s₂ o,
    stepByte key i (inn₁, out₁, s₁) (inn₂, out₂, s₂) o → frame.rel s₁ s₂
  sound : ∀ key i inn₁ out₁ s₁ inn₂ out₂ s₂ o,
    stepByte key i (inn₁, out₁, s₁) (inn₂, out₂, s₂) o →
    let b : UInt8 := if i < key.size then key.get! i else 0
    inn₂ = inn₁.push (b ^^^ 0x36) ∧ out₂ = out₁.push (b ^^^ 0x5c)

/-- Fn 7: `Secp256k1_SHA256_hmac` (162 insns). -/
structure HmacContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : ByteArray → ByteArray → σ → σ → Bytes 32 → Obs → Prop
  frameKept : ∀ key msg s t out o, step key msg s t out o → frame.rel s t
  sound : ∀ key msg s t out o, step key msg s t out o → out = rs.hmac key msg

/-! ## Layer 3: RFC6979 Contracts (Functions 8–11) -/

/-- Fn 8: `Secp256k1_RFC6979_start` (243 insns). -/
structure Rfc6979StartContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : ByteArray → σ → σ → Rfc6979State → Obs → Prop
  frameKept : ∀ kd s t st o, step kd s t st o → frame.rel s t
  sound : ∀ kd s t st o, step kd s t st o → st = rs.rfcStart kd

/-- Fn 9: `Secp256k1_RFC6979_next` (215 insns). -/
structure Rfc6979NextContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Rfc6979State → σ → σ → (Bytes 32 × Rfc6979State) → Obs → Prop
  frameKept : ∀ st s t res o, step st s t res o → frame.rel s t
  sound : ∀ st s t res o, step st s t res o → res = rs.rfcNext st

/-- Fn 10: `Secp256k1_RFC6979_nonceLoop` (90 insns).
Attempt index `index` and target `counter` are public (D2874). -/
structure Rfc6979NonceLoopContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Rfc6979State → UInt32 → UInt32 → σ → σ → Bytes 32 → Obs → Prop
  frameKept : ∀ st counter idx s t out o, step st counter idx s t out o → frame.rel s t
  sound : ∀ st counter idx s t out o,
    step st counter idx s t out o → out = rs.rfcNonceLoop st counter idx

/-- Fn 11: `Secp256k1_RFC6979_nonce` (984 insns). -/
structure Rfc6979NonceContract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Bytes 32 → Bytes 32 → UInt32 → Option (Bytes 32) → Option (Bytes 16) →
    σ → σ → Bytes 32 → Obs → Prop
  frameKept : ∀ msg key c data alg s t out o, step msg key c data alg s t out o → frame.rel s t
  sound : ∀ msg key c data alg s t out o,
    step msg key c data alg s t out o → out = rs.rfcNonce msg key c data alg

/-! ## Layer 4: C/FFI Wrappers (Functions 12–13) & Plug into E1 -/

/-- Fn 12: `secp_lean_nonce_rfc6979` (151 insns, `ECDSA.lean:365-368`). -/
structure LeanNonceRfc6979Contract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Bytes 32 → Bytes 32 → Option (Bytes 32) → Option (Bytes 16) → UInt32 →
    σ → σ → Option (Bytes 32) → Obs → Prop
  frameKept : ∀ msg key data alg c s t out o, step msg key data alg c s t out o → frame.rel s t
  sound : ∀ msg key data alg c s t nonce o,
    step msg key data alg c s t (some nonce) o → nonce = rs.rfcNonce msg key c data alg

/-- Fn 13: `nonce_rfc6979` (156 insns, `native/context.c:619-625`),
specializing `algorithm = NULL` as invoked by `ecdsa_sign_inner`. -/
structure NonceRfc6979Contract (σ Obs : Type) (frame : FrameRel σ) (rs : Rfc6979Spec) where
  step : Bytes 32 → Bytes 32 → Option (Bytes 32) → UInt32 → σ → σ → Option (Bytes 32) → Obs → Prop
  frameKept : ∀ msg sk nd c s t out o, step msg sk nd c s t out o → frame.rel s t
  sound : ∀ msg sk nd c s t nonce o,
    step msg sk nd c s t (some nonce) o → nonce = rs.rfcNonce msg sk c nd none

/-- Plug Option B (`nonce_rfc6979`) directly into E1's `NonceCalleeContract` slot. -/
def nonceRfc6979_as_nonceCallee {σ Obs : Type} {frame : FrameRel σ} {rs : Rfc6979Spec}
    (rc : NonceRfc6979Contract σ Obs frame rs) :
    NonceCalleeContract σ Obs frame where
  step := rc.step
  frameKept := rc.frameKept
  spec msg sk nd c nonce := nonce = rs.rfcNonce msg sk c nd none
  sound := rc.sound

/-- End-to-end E1 + Option-B composition: `secp256k1_ecdsa_sign` instantiated with
`nonce_rfc6979` (`NonceRfc6979Contract`) satisfies `EcdsaSignContract` with the exact
RFC6979 nonce `rs.rfcNonce msg sk (UInt32.ofNat k) nd none`. -/
theorem ecdsa_sign_optionB_of_callees {σ Obs : Type} {frame : FrameRel σ}
    {innerCleared signCleared : σ → Prop}
    (es : EcdsaSpec) (rs : Rfc6979Spec)
    (rc : NonceRfc6979Contract σ Obs frame rs)
    (ac : AttemptCalleeContract σ Obs frame es)
    (ccInner : ClearCalleeContract σ frame innerCleared)
    (vc : VerifyKeyCalleeContract σ Obs frame es)
    (ccSign : ClearCalleeContract σ frame signCleared)
    (ctx : Bytes 200) (msg : Bytes 32) (sk : Bytes 32) (nd : Option (Bytes 32))
    {k : Nat} {s s1 s2 s3 t : σ} {exit : InnerLoopExit} {os : List (Obs × Option Obs)}
    {vok : Bool} {ov : Obs}
    (hinner : RetryLoop.Run (innerRetrySpec (nonceRfc6979_as_nonceCallee rc) ac ctx msg sk nd)
      0 k s s1 exit os)
    (hclrInner : ccInner.step s1 s2)
    (hver :
      let io := innerEpilogue (es.secretValid sk) exit
      (io.ret = true → vc.step sk msg (sig64Of65 io.output) s2 s3 vok ov) ∧
      (io.ret = false → s3 = s2 ∧ vok = false))
    (hclrSign : ccSign.step s3 t) :
    let io := innerEpilogue (es.secretValid sk) exit
    let finalRet := io.ret && vok
    let finalSig := maskBytes finalRet (sig64Of65 io.output)
    EcdsaSignContract es (nonceRfc6979_as_nonceCallee rc) signCleared ctx msg sk nd k s t
      ⟨finalRet, finalSig⟩ :=
  ecdsa_sign_of_callees (nonceRfc6979_as_nonceCallee rc) ac ccInner vc ccSign
    ctx msg sk nd hinner hclrInner hver hclrSign

/-! ## Non-Vacuity / Satisfiability Witness (routed through `ecdsa_sign_optionB_of_callees`) -/

/-- Joint satisfiability witness (LOW-2): routes a concrete returning execution through
`ecdsa_sign_optionB_of_callees` (exercising `RetryLoop.Run.exit`, `NonceRfc6979Contract`,
`AttemptCalleeContract`, `VerifyKeyCalleeContract`, `ClearCalleeContract`, and `innerEpilogue`). -/
theorem e1_optionB_nonvacuous :
    ∃ (es : EcdsaSpec) (rs : Rfc6979Spec)
      (frame : FrameRel Bool) (signCleared : Bool → Prop)
      (rc : NonceRfc6979Contract Bool Unit frame rs)
      (ctx : Bytes 200) (msg sk : Bytes 32) (s t : Bool) (out : SignOutcome),
      out.ret = true ∧
      EcdsaSignContract es (nonceRfc6979_as_nonceCallee rc) signCleared ctx msg sk none 0 s t out := by
  let z32 := zeroBytes 32
  let z200 := zeroBytes 200
  let okRes : Bytes 66 :=
    ⟨ByteArray.mk (#[1] ++ Array.replicate 65 0), by simp [ByteArray.size]⟩
  have hok0 : okRes.val.get! 0 ≠ 0 := by decide
  let es : EcdsaSpec := {
    secretValid := fun _ => true
    attemptValid := fun _ _ _ _ _ => True
    verifyKeyOk := fun _ _ _ => true
    verifySound := fun _ _ _ => True
    verifyKey_sound := fun _ _ _ _ => trivial
  }
  let zSt : Sha256State := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let zRfc : Rfc6979State := ⟨z32, z32, false⟩
  let rs : Rfc6979Spec := {
    shaInitial := zSt
    stateToBytes := fun _ => z32
    compress := fun _ _ => zSt
    sha256 := fun _ => z32
    hmac := fun _ _ => z32
    reduceMsg := fun _ => z32
    rfcStart := fun _ => zRfc
    rfcNext := fun _ => (z32, zRfc)
    rfcNonceLoop := fun _ _ _ => z32
    rfcNonce := fun _ _ _ _ _ => z32
    rfcNonce_eq := fun _ _ _ _ _ => rfl
  }
  let frame : FrameRel Bool := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  let cleared : Bool → Prop := fun b => b = true
  let rc : NonceRfc6979Contract Bool Unit frame rs := {
    step := fun _ _ _ _ _ _ out _ => out = some z32
    frameKept := fun _ _ _ _ _ _ _ _ _ => trivial
    sound := fun _ _ _ _ _ _ _ _ h => by cases h; rfl
  }
  let ac : AttemptCalleeContract Bool Unit frame es := {
    step := fun _ _ _ _ _ _ out _ => out = some okRes
    frameKept := fun _ _ _ _ _ _ _ _ _ => trivial
    sound := fun _ _ _ _ _ _ _ _ _ _ => trivial
  }
  let vc : VerifyKeyCalleeContract Bool Unit frame es := {
    step := fun _ _ _ _ _ ok _ => ok = true
    frameKept := fun _ _ _ _ _ _ _ _ => trivial
    sound := fun _ _ _ _ _ _ _ h => h
  }
  let cc : ClearCalleeContract Bool frame cleared := {
    step := fun _ t => t = true
    frameKept := fun _ _ _ => trivial
    establishes := fun _ _ h => h
  }
  let exit : InnerLoopExit := .succeeded z32 okRes
  have hrun : RetryLoop.Run
      (innerRetrySpec (nonceRfc6979_as_nonceCallee rc) ac z200 z32 z32 none)
      0 0 false false exit [((), some ())] :=
    RetryLoop.Run.exit (InnerAttempt.ok (mid := false) rfl rfl hok0)
  have hcomp := ecdsa_sign_optionB_of_callees es rs rc ac cc vc cc z200 z32 z32 none
    (s := false) (s1 := false) (s2 := true) (s3 := true) (t := true)
    (vok := true) (ov := ()) hrun rfl ⟨fun _ => rfl, fun h => by cases h⟩ rfl
  exact ⟨es, rs, frame, cleared, rc, z200, z32, z32, false, true, _, rfl, hcomp⟩

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign
end
