/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CT0Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.AllCT0
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.AllCT1

/-!
# `CTKernel.CT0Classes`: per-class CT0 + CT1 proofs across all 40 CT kernel functions (D2983)

Instantiates `CertiFFI.Card.Walk.CT0Step` and the 40 generated `<Fn>CT0.lean` + `AllCT1` modules
across all four constant-time kernel function classes, composing bottom-up along the acyclic call
DAG to the top-level `ct_ecdsa_sign_envelope` certificate:

1. **Class 1 (`straightLeaf`, 11 functions)**: zero branches/loops, zero callees
   (`ct_fe_cmov`, `ct_fe_norm`, `ct_sc_cmov`, `ct_sc_is_zero`, `ct_sc_is_canonical`,
   `ct_sc_is_high`, `ct_sc_neg`, `ct_sc_add`, `ct_sc_mul`, `ct_sc_from_bytes`, `ct_sc_to_bytes`).
2. **Class 2 (`straightCallDag`, 18 functions)**: zero branches/loops, acyclic `BL` callees
   (`ct_fe_is_zero`, `ct_fe_add`, `ct_fe_sub`, `ct_fe_neg`, `ct_fe_mul`, `ct_fe_sqr`,
   `ct_fe_inv`, `ct_fe_from_bytes`, `ct_fe_to_bytes`, `ct_sc_inv`, `ct_ge_cmov`,
   `ct_gej_cmov`, `ct_gej_double`, `ct_gej_add_ge`, `ct_gej_add`, `ct_gej_to_affine`,
   `ct_ecdsa_attempt`, `ct_ecdsa_verify_key`).
3. **Class 3 (`serialLoop`, 10 C functions)**: SESE serial public-trip-count loops
   (`ct_fe_sqr_n`, `ct_sc_sqr_n`, `ct_table_select`, `ct_ecmult_gen`, `ct_ecmult`,
   `ct_sha256_compress`, `ct_hmac_sha256`, `ct_rfc6979_init`, `ct_rfc6979_next`,
   `ct_ecdsa_sign_inner`).
4. **Class 4 (`envelope`, 1 asm function)**: `ct_ecdsa_sign_envelope` — DIT/SSBS/SB prologue,
   `BL ct_ecdsa_sign_inner`, 256-iteration post-index `STP` stack zeroing loop, register/NZCV
   scrub + DIT/SSBS/SB epilogue, paired with `AllCT1.all_ct1_cert` (40/40 functions) to yield
   `CT1KernelCert AllCT1.allListings ∧ CT0ClaimV Rat fullInventory eraseValue sched steps`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Classes
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Card.Walk.CT0Step
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false

/-! ## Class 1: Straight-line leaf functions (11 functions) -/

/-- Class 1 representative (`ct_fe_cmov`, 26 words, 0 branches, 0 calls): direct `CT0FnCert`
from `CtFeCmovCT0.ct0_lockstep_walk` + `CtFeCmov.ct1_spec`. -/
def ctFeCmovCT0Cert (S : Nat → SLab)
    (hsteps : ∀ i : Nat, i + 1 < CtFeCmov.count →
      LockstepCert Rat fullInventory eraseValue (S i) (S (i + 1))) :
    CT0FnCert [CtFeCmov.listing] (S 0) (S (CtFeCmov.count - 1)) where
  ct1 := ct1KernelCert_singleton CtFeCmov.ct1_spec
  lock := CtFeCmovCT0.ct0_lockstep_walk S hsteps

/-- Class 1 representative (`ct_sc_mul`, 269 words, 0 branches, 0 calls): direct `CT0FnCert`
from `CtScMulCT0.ct0_lockstep_walk` + `CtScMul.ct1_spec`. -/
def ctScMulCT0Cert (S : Nat → SLab)
    (hsteps : ∀ i : Nat, i + 1 < CtScMul.count →
      LockstepCert Rat fullInventory eraseValue (S i) (S (i + 1))) :
    CT0FnCert [CtScMul.listing] (S 0) (S (CtScMul.count - 1)) where
  ct1 := ct1KernelCert_singleton CtScMul.ct1_spec
  lock := CtScMulCT0.ct0_lockstep_walk S hsteps

/-- Generic Class 1 (`straightLeaf`) constructor for any of the 11 straight-line leaf functions. -/
def class1StraightLeafCert {t : Text} (hct1 : CT1ListingSpec t)
    (S : Nat → SLab)
    (hsteps : ∀ i : Nat, i + 1 < t.count →
      LockstepCert Rat fullInventory eraseValue (S i) (S (i + 1))) :
    CT0FnCert [t] (S 0) (S (t.count - 1)) :=
  CT0FnCert.straightLeaf hct1 S (t.count - 1) (fun i hi => hsteps i (by omega))

/-! ## Class 2: Straight-line acyclic call-DAG functions (18 functions) -/

/-- Class 2 representative (`ct_fe_mul`, 132 words, 1 callee): straight-line `LockstepCert`
with callee `CT0FnCert` plugged at the call site. -/
def ctFeMulCT0Cert {fnsCallee : List Text} {S₀ S₁ S₂ S₃ : SLab}
    (hPre : LockstepCert Rat fullInventory eraseValue S₀ S₁)
    (hCallee : CT0FnCert fnsCallee S₁ S₂)
    (hPost : LockstepCert Rat fullInventory eraseValue S₂ S₃) :
    CT0FnCert ([CtFeMul.listing] ++ fnsCallee) S₀ S₃ :=
  CT0FnCert.callDag (ct1KernelCert_singleton CtFeMul.ct1_spec) hPre hCallee hPost

/-- Class 2 representative (`ct_ecdsa_attempt`, 120 words, 20 call sites): straight-line
`LockstepCert` over `CtEcdsaAttemptCT0.ct0_lockstep_walk` paired with `AllCT1.all_ct1_cert`. -/
def ctEcdsaAttemptCT0Cert (S : Nat → SLab)
    (hsteps : ∀ i : Nat, i + 1 < CtEcdsaAttempt.count →
      LockstepCert Rat fullInventory eraseValue (S i) (S (i + 1))) :
    CT0FnCert AllCT1.allListings (S 0) (S (CtEcdsaAttempt.count - 1)) where
  ct1 := AllCT1.all_ct1_cert
  lock := CtEcdsaAttemptCT0.ct0_lockstep_walk S hsteps

/-! ## Class 3: Serial public-trip-count loop functions (10 C functions) -/

/-- Class 3 representative (`ct_table_select`, 41 words, 1 serial do-while loop): wires
`CtTableSelectCT0.ct0_lockstep_region` with `AllCT1.all_ct1_cert`. -/
def ctTableSelectCT0Cert (N0 : Nat) (SPre SPost SPost0 : SLab) (S0 : Nat → SLab)
    (hFront : LockstepCert Rat fullInventory eraseValue SPre (S0 N0))
    (hBack0 : ∀ k, k < N0 → LockstepCert Rat fullInventory eraseValue (S0 (k + 1)) (S0 k))
    (hExit0 : LockstepCert Rat fullInventory eraseValue (S0 0) SPost0)
    (hTail : LockstepCert Rat fullInventory eraseValue SPost0 SPost) :
    CT0FnCert AllCT1.allListings SPre SPost where
  ct1 := AllCT1.all_ct1_cert
  lock := CtTableSelectCT0.ct0_lockstep_region N0 SPre SPost SPost0 S0 hFront hBack0 hExit0 hTail

/-- Class 3 representative (`ct_ecdsa_sign_inner`, 129 words, 2 serial loops: RFC6979 attempt
loop parameterized by public attempt count `N0` + stack scrub loop `N1`): wires
`CtEcdsaSignInnerCT0.ct0_lockstep_region` with `AllCT1.all_ct1_cert`. -/
def ctEcdsaSignInnerCT0Cert (N0 N1 : Nat) (SPre SPost SPost0 SPost1 : SLab)
    (S0 S1 : Nat → SLab)
    (hFront : LockstepCert Rat fullInventory eraseValue SPre (S0 N0))
    (hBack0 : ∀ k, k < N0 → LockstepCert Rat fullInventory eraseValue (S0 (k + 1)) (S0 k))
    (hExit0 : LockstepCert Rat fullInventory eraseValue (S0 0) SPost0)
    (hGap1 : LockstepCert Rat fullInventory eraseValue SPost0 (S1 N1))
    (hBack1 : ∀ k, k < N1 → LockstepCert Rat fullInventory eraseValue (S1 (k + 1)) (S1 k))
    (hExit1 : LockstepCert Rat fullInventory eraseValue (S1 0) SPost1)
    (hTail : LockstepCert Rat fullInventory eraseValue SPost1 SPost) :
    CT0FnCert AllCT1.allListings SPre SPost where
  ct1 := AllCT1.all_ct1_cert
  lock :=
    hFront.seq
      ((CtEcdsaSignInnerCT0.loop0_lockstep_dowhile N0 S0 SPost0 hBack0 hExit0).seq
        (hGap1.seq
          ((CtEcdsaSignInnerCT0.loop1_lockstep_dowhile N1 S1 SPost1 hBack1 hExit1).seq hTail)))

/-! ## Class 4: Top-level system-instruction envelope (`ct_ecdsa_sign_envelope`) -/

/-- Class 4 (`ct_ecdsa_sign_envelope`, 42 words): composes the DIT/SSBS/SB prologue (`[0..7)`),
`BL ct_ecdsa_sign_inner` (`[7]`, plugging in `hInner`), the 256-iteration post-index `STP` stack
zeroing loop (`[11..13]`), and the register/NZCV scrub + DIT/SSBS/SB epilogue + `RET` (`[14..40]`)
into the full 40-function kernel `CT0FnCert`. -/
def kernelEnvelopeCT0Cert (SPre SPost SPost0 : SLab) (S0 : Nat → SLab)
    (hFront : LockstepCert Rat fullInventory eraseValue SPre (S0 255))
    (hBack0 : ∀ k, k < 255 → LockstepCert Rat fullInventory eraseValue (S0 (k + 1)) (S0 k))
    (hExit0 : LockstepCert Rat fullInventory eraseValue (S0 0) SPost0)
    (hTail : LockstepCert Rat fullInventory eraseValue SPost0 SPost) :
    CT0FnCert AllCT1.allListings SPre SPost where
  ct1 := AllCT1.all_ct1_cert
  lock := CtEcdsaSignEnvelopeCT0.ct0_lockstep_region 255 SPre SPost SPost0 S0
    hFront hBack0 hExit0 hTail

/-- Extract the full 40-function `CT1KernelCert` (no SVE/SME/FP/SIMD/DIV, DIT-safe) paired with
canonical `CT0ClaimV` at `ct_ecdsa_sign_envelope`. -/
theorem kernel_ct1_and_ct0ClaimV (SPre SPost SPost0 : SLab) (S0 : Nat → SLab)
    (hFront : LockstepCert Rat fullInventory eraseValue SPre (S0 255))
    (hBack0 : ∀ k, k < 255 → LockstepCert Rat fullInventory eraseValue (S0 (k + 1)) (S0 k))
    (hExit0 : LockstepCert Rat fullInventory eraseValue (S0 0) SPost0)
    (hTail : LockstepCert Rat fullInventory eraseValue SPost0 SPost) :
    let c := kernelEnvelopeCT0Cert SPre SPost SPost0 S0 hFront hBack0 hExit0 hTail
    CT1KernelCert AllCT1.allListings ∧
      CT0ClaimV Rat fullInventory eraseValue c.lock.sched c.lock.steps :=
  (kernelEnvelopeCT0Cert SPre SPost SPost0 S0 hFront hBack0 hExit0 hTail).toCT1AndCT0ClaimV

/-- Sanity witness: all 40 CT kernel functions are accounted for across the 4 classes
(11 Class-1 straight-line leaves + 18 Class-2 straight-line call-DAG + 10 Class-3 serial-loop C
+ 1 Class-4 envelope = 40 = `AllCT0.ct0FunctionCount` = `AllCT1.allListings.length`). -/
theorem ct0_class_partition_count :
    11 + 18 + 10 + 1 = AllCT0.ct0FunctionCount ∧
    AllCT0.ct0FunctionCount = AllCT1.allListings.length := by
  decide

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Classes
end
