/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.AllCT1

/-! Ten loop functions. Each span includes its final instruction. Loop counts
below count *taken* back edges, with a separate final pass. Selecting a route
does not prove a branch condition: the Word.up and PC fields must establish it. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Loops
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Walk.CT0Step CT0Route
set_option autoImplicit false
set_option maxRecDepth 4096

variable (c : Context) {p q : Point}

local infixr:60 " ⟫ " => Route.seq

open CtFeSqrN in
def ctFeSqrNRoute (rounds : Nat) : Route c listing 0 count :=
  (if rounds = 0 then (span c listing 0 9 16) else
    (span c listing 0 10 11) ⟫ (span c listing 11 15 11).loop (rounds - 1) ⟫ (span c listing 11 15 16)) ⟫
  (span c listing 16 23 24)

def ctFeSqrNCert (rounds : Nat) (h : (ctFeSqrNRoute c rounds).Input p q) :
    CT0FnCert [CtFeSqrN.listing] (p.lab c) (q.lab c) :=
  (ctFeSqrNRoute c rounds).cert CtFeSqrN.ct1_spec h

open CtScSqrN in
def ctScSqrNRoute (rounds : Nat) : Route c listing 0 count :=
  (if rounds = 0 then (span c listing 0 9 17) else
    (span c listing 0 10 11) ⟫ (span c listing 11 16 11).loop (rounds - 1) ⟫ (span c listing 11 16 17)) ⟫
  (span c listing 17 24 25)

def ctScSqrNCert (rounds : Nat) (h : (ctScSqrNRoute c rounds).Input p q) :
    CT0FnCert [CtScSqrN.listing] (p.lab c) (q.lab c) :=
  (ctScSqrNRoute c rounds).cert CtScSqrN.ct1_spec h

open CtTableSelect in
def ctTableSelectRoute : Route c listing 0 count :=
  (span c listing 0 14 15) ⟫
  (span c listing 15 25 15).loop 14 ⟫ (span c listing 15 25 26) ⟫
  (span c listing 26 40 41)

def ctTableSelectCert (h : (ctTableSelectRoute c).Input p q) :
    CT0FnCert [CtTableSelect.listing] (p.lab c) (q.lab c) :=
  (ctTableSelectRoute c).cert CtTableSelect.ct1_spec h

open CtEcmult in
def ctEcmultRoute : Route c listing 0 count :=
  (span c listing 0 17 18) ⟫
  (span c listing 18 32 18).loop 63 ⟫ (span c listing 18 32 33) ⟫
  (span c listing 33 34 35) ⟫
  (span c listing 35 49 35).loop 63 ⟫ (span c listing 35 49 50) ⟫
  (span c listing 50 51 52) ⟫
  (span c listing 52 66 52).loop 63 ⟫ (span c listing 52 66 67) ⟫
  (span c listing 67 68 69) ⟫
  (span c listing 69 83 69).loop 63 ⟫ (span c listing 69 83 84) ⟫
  (span c listing 84 101 102)

def ctEcmultCert (h : (ctEcmultRoute c).Input p q) :
    CT0FnCert [CtEcmult.listing] (p.lab c) (q.lab c) :=
  (ctEcmultRoute c).cert CtEcmult.ct1_spec h

open CtEcmultGen in
def ctEcmultGenRoute : Route c listing 0 count :=
  (span c listing 0 15 16) ⟫
  (span c listing 16 38 16).loop 15 ⟫ (span c listing 16 38 39) ⟫
  (span c listing 39 40 41) ⟫
  (span c listing 41 63 41).loop 15 ⟫ (span c listing 41 63 64) ⟫
  (span c listing 64 65 66) ⟫
  (span c listing 66 88 66).loop 15 ⟫ (span c listing 66 88 89) ⟫
  (span c listing 89 90 91) ⟫
  (span c listing 91 113 91).loop 15 ⟫ (span c listing 91 113 114) ⟫
  (span c listing 114 130 131)

def ctEcmultGenCert (h : (ctEcmultGenRoute c).Input p q) :
    CT0FnCert [CtEcmultGen.listing] (p.lab c) (q.lab c) :=
  (ctEcmultGenRoute c).cert CtEcmultGen.ct1_spec h

open CtSha256Compress in
def ctSha256CompressRoute : Route c listing 0 count :=
  (span c listing 0 5 6) ⟫
  (span c listing 6 10 6).loop 15 ⟫ (span c listing 6 10 11) ⟫
  (span c listing 11 13 14) ⟫
  (span c listing 14 31 14).loop 47 ⟫ (span c listing 14 31 32) ⟫
  (span c listing 32 47 48) ⟫
  (span c listing 48 81 48).loop 63 ⟫ (span c listing 48 81 82) ⟫
  (span c listing 82 98 99)

def ctSha256CompressCert (h : (ctSha256CompressRoute c).Input p q) :
    CT0FnCert [CtSha256Compress.listing] (p.lab c) (q.lab c) :=
  (ctSha256CompressRoute c).cert CtSha256Compress.ct1_spec h

open CtHmacSha256 in
def ctHmacSha256Route (bytes : Fin (2 ^ 32)) : Route c listing 0 count :=
  (span c listing 0 15 16) ⟫
  (span c listing 16 20 16).loop 31 ⟫ (span c listing 16 20 21) ⟫
  (if bytes.val < 64 then (span c listing 21 47 59) ⟫ (span c listing 59 60 61) else
    (span c listing 21 49 50) ⟫ (span c listing 50 56 50).loop (bytes.val / 64 - 1) ⟫
    (span c listing 50 58 61)) ⟫
  (if bytes.val % 64 = 0 then (span c listing 61 67 87) ⟫ (span c listing 87 89 90) else
    (span c listing 61 70 71) ⟫ (span c listing 71 74 71).loop (bytes.val % 64 - 1) ⟫
    (if bytes.val % 64 ≤ 55 then (span c listing 71 78 90) else (span c listing 71 86 90))) ⟫
  (span c listing 90 139 140) ⟫
  (span c listing 140 144 140).loop 31 ⟫ (span c listing 140 165 166) ⟫
  (span c listing 166 169 166).loop 31 ⟫ (span c listing 166 207 208)

def ctHmacSha256Cert (bytes : Fin (2 ^ 32)) (h : (ctHmacSha256Route c bytes).Input p q) :
    CT0FnCert [CtHmacSha256.listing] (p.lab c) (q.lab c) :=
  (ctHmacSha256Route c bytes).cert CtHmacSha256.ct1_spec h

open CtRfc6979Init in
def ctRfc6979InitRoute (aux : Bool) : Route c listing 0 count :=
  (span c listing 0 18 19) ⟫
  (span c listing 19 22 19).loop 31 ⟫ (span c listing 19 22 23) ⟫
  (if aux then (span c listing 23 26 27) ⟫ (span c listing 27 30 27).loop 31 ⟫ (span c listing 27 30 31)
    else (span c listing 23 23 31)) ⟫
  (span c listing 31 32 33) ⟫
  (span c listing 33 38 33).loop 31 ⟫ (span c listing 33 42 43) ⟫
  (span c listing 43 46 43).loop 31 ⟫ (span c listing 43 64 65) ⟫
  (span c listing 65 68 65).loop 31 ⟫ (span c listing 65 86 87)

def ctRfc6979InitCert (aux : Bool) (h : (ctRfc6979InitRoute c aux).Input p q) :
    CT0FnCert [CtRfc6979Init.listing] (p.lab c) (q.lab c) :=
  (ctRfc6979InitRoute c aux).cert CtRfc6979Init.ct1_spec h

open CtRfc6979Next in
def ctRfc6979NextRoute (retry : Bool) : Route c listing 0 count :=
  (if retry then (span c listing 0 11 12) ⟫ (span c listing 12 15 12).loop 31 ⟫ (span c listing 12 26 27)
    else (span c listing 0 8 27)) ⟫
  (span c listing 27 33 34) ⟫ (span c listing 34 37 34).loop 31 ⟫ (span c listing 34 44 45)

def ctRfc6979NextCert (retry : Bool) (h : (ctRfc6979NextRoute c retry).Input p q) :
    CT0FnCert [CtRfc6979Next.listing] (p.lab c) (q.lab c) :=
  (ctRfc6979NextRoute c retry).cert CtRfc6979Next.ct1_spec h

/-- A successful attempt is zero-based. Exhaustion runs all 256 attempts.
The invalid-key path bypasses the retry region altogether. -/
inductive SignExit where
  | invalid
  | success (attempt : Fin 256)
  | exhausted

open CtEcdsaSignInner in
def ctEcdsaSignInnerRoute (exit : SignExit) : Route c listing 0 count :=
  let failure := (span c listing 41 107 122)
  let back := (span c listing 28 40 28)
  let body : Route c listing 0 122 :=
    match exit with
    | .invalid => (span c listing 0 20 41) ⟫ failure
    | .success attempt =>
      (span c listing 0 27 28) ⟫ back.loop attempt.val ⟫ (span c listing 28 38 108) ⟫
      (span c listing 108 115 116) ⟫ (span c listing 116 121 116).loop 64 ⟫ (span c listing 116 121 122)
    | .exhausted => (span c listing 0 27 28) ⟫ back.loop 255 ⟫ (span c listing 28 40 41) ⟫ failure
  body ⟫ (span c listing 122 128 129)

def ctEcdsaSignInnerCert (exit : SignExit) (h : (ctEcdsaSignInnerRoute c exit).Input p q) :
    CT0FnCert [CtEcdsaSignInner.listing] (p.lab c) (q.lab c) :=
  (ctEcdsaSignInnerRoute c exit).cert CtEcdsaSignInner.ct1_spec h

/-- Local counts through RET, before charging any callees. -/
theorem inner_steps (exit : SignExit) :
    (ctEcdsaSignInnerRoute c exit).localSteps =
      match exit with
      | .invalid => 95
      | .success attempt => 444 + 13 * attempt.val
      | .exhausted => 3430 := by
  cases exit with
  | invalid =>
    change 21 + 67 + 7 = 95
    decide
  | exhausted =>
    change 28 + (13 * 255 + (13 + 67)) + 7 = 3430
    decide
  | success a =>
    change 28 + (13 * a.val + (11 + (8 + (384 + 6)))) + 7 = 444 + 13 * a.val
    omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Loops
end
