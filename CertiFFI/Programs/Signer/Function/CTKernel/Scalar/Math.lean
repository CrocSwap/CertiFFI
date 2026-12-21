/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.AddChain
public import CertiFFI.Math.Limbs4

/-! # Pure secp256k1 Scalar Arithmetic Specification & Limb-Level Soundness (D2915)

Pure mathematical models and mod-`n` correctness proofs for all 11 functions in `ct_sc.c`:
`ct_sc_cmov`, `ct_sc_is_zero`, `ct_sc_is_canonical`, `ct_sc_is_high`, `ct_sc_neg`,
`ct_sc_add`, `ct_sc_mul`, `ct_sc_sqr_n`, `ct_sc_inv`, `ct_sc_from_bytes`, `ct_sc_to_bytes`.

Zero machine-state / IsaWitness / OSWitness dependencies; plugs directly into the D2907
generated walk postconditions. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk.AddChain
set_option autoImplicit false

/-! ## 1. secp256k1 Scalar Modulus Constants -/

/-- secp256k1 group order `n`. -/
def scN : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- `C = 2^256 - n`. -/
def scC : Nat :=
  0x14551231950B75FC4402DA1732FC9BEBF

/-- `floor(n / 2)` for low-S canonicalization. -/
def scH : Nat :=
  0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0

def scN0 : BitVec 64 := 0xBFD25E8CD0364141#64
def scN1 : BitVec 64 := 0xBAAEDCE6AF48A03B#64
def scN2 : BitVec 64 := 0xFFFFFFFFFFFFFFFE#64
def scN3 : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

def scC0 : BitVec 64 := 0x402DA1732FC9BEBF#64
def scC1 : BitVec 64 := 0x4551231950B75FC4#64
def scC2 : BitVec 64 := 0x0000000000000001#64

def scH0 : BitVec 64 := 0xDFE92F46681B20A0#64
def scH1 : BitVec 64 := 0x5D576E7357A4501D#64
def scH2 : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def scH3 : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64

theorem scC_add_scN : scC + scN = 2 ^ 256 := by decide
theorem scH_eq_div2 : scH = scN / 2 := by decide
theorem scN_pos : 0 < scN := by decide
theorem scN_lt_256 : scN < 2 ^ 256 := by decide
theorem two256_lt_two_scN : 2 ^ 256 < 2 * scN := by decide
theorem scC_lt_scN : scC < scN := by decide

theorem two256_mod_scN : (2 ^ 256) % scN = scC := by decide

/-! ## 2. 4×64 Little-Endian Limb Representation -/

/-- 4×64-bit little-endian limb representation matching `sc_t` in `ct_kernel.h`. -/
abbrev ScLimbs := Limbs4



/-- Natural-number value of 4 little-endian 64-bit limbs. -/
def val4 (d0 d1 d2 d3 : BitVec 64) : Nat :=
  d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat

def ScLimbs.toNat (a : ScLimbs) : Nat :=
  val4 a.d0 a.d1 a.d2 a.d3

theorem ScLimbs.toNat_eq_val (a : ScLimbs) : a.toNat = a.val := by
  unfold ScLimbs.toNat val4 Limbs4.val; omega

def ScLimbs.Canonical (a : ScLimbs) : Prop :=
  a.toNat < scN

theorem val4_lt (d0 d1 d2 d3 : BitVec 64) : val4 d0 d1 d2 d3 < 2 ^ 256 := by
  unfold val4
  have h0 := d0.isLt; have h1 := d1.isLt; have h2 := d2.isLt; have h3 := d3.isLt
  omega

theorem ScLimbs.toNat_lt (a : ScLimbs) : a.toNat < 2 ^ 256 :=
  val4_lt a.d0 a.d1 a.d2 a.d3

theorem ScLimbs.ext_of_toNat {a b : ScLimbs} (h : a.toNat = b.toNat) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [ScLimbs.toNat, val4] at h
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have h0 : a0.toNat = b0.toNat := by omega
  have h1 : a1.toNat = b1.toNat := by omega
  have h2 : a2.toNat = b2.toNat := by omega
  have h3 : a3.toNat = b3.toNat := by omega
  congr 1 <;> exact BitVec.eq_of_toNat_eq (by assumption)

theorem val4_scN : val4 scN0 scN1 scN2 scN3 = scN := by decide
theorem val4_scH : val4 scH0 scH1 scH2 scH3 = scH := by decide
theorem val4_scC : val4 scC0 scC1 scC2 0#64 = scC := by decide

/-- Construct canonical `ScLimbs` from a `Nat`. -/
def ScLimbs.ofNat (x : Nat) : ScLimbs :=
  ⟨BitVec.ofNat 64 x, BitVec.ofNat 64 (x / 2 ^ 64),
   BitVec.ofNat 64 (x / 2 ^ 128), BitVec.ofNat 64 (x / 2 ^ 192)⟩

theorem ScLimbs.toNat_ofNat {x : Nat} (hx : x < 2 ^ 256) : (ScLimbs.ofNat x).toNat = x := by
  unfold ScLimbs.ofNat ScLimbs.toNat val4
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## 3. Core 4-Limb Add / Sub / Mask Primitives -/

/-- Exact 4-limb subtraction with borrow: returns `(diff, borrow ∈ {0, 1})`. -/
def sub4 (a b : ScLimbs) : ScLimbs × Nat :=
  let d0 := (a.d0.toNat + 2 ^ 64 - b.d0.toNat) % 2 ^ 64
  let bw0 := if a.d0.toNat < b.d0.toNat then 1 else 0
  let d1 := (a.d1.toNat + 2 ^ 64 - b.d1.toNat - bw0) % 2 ^ 64
  let bw1 := if a.d1.toNat < b.d1.toNat + bw0 then 1 else 0
  let d2 := (a.d2.toNat + 2 ^ 64 - b.d2.toNat - bw1) % 2 ^ 64
  let bw2 := if a.d2.toNat < b.d2.toNat + bw1 then 1 else 0
  let d3 := (a.d3.toNat + 2 ^ 64 - b.d3.toNat - bw2) % 2 ^ 64
  let bw3 := if a.d3.toNat < b.d3.toNat + bw2 then 1 else 0
  (⟨BitVec.ofNat 64 d0, BitVec.ofNat 64 d1, BitVec.ofNat 64 d2, BitVec.ofNat 64 d3⟩, bw3)

theorem sub4_spec (a b : ScLimbs) :
    let (d, bw) := sub4 a b
    (bw = 1 ↔ a.toNat < b.toNat) ∧
    (bw = 0 ↔ b.toNat ≤ a.toNat) ∧
    (b.toNat ≤ a.toNat → d.toNat = a.toNat - b.toNat) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  dsimp only [sub4, ScLimbs.toNat, val4]
  simp only [BitVec.toNat_ofNat]
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  split <;> split <;> split <;> split <;> omega

/-- Exact 4-limb addition with carry: returns `(sum, carry ∈ {0, 1})`. -/
def add4 (a b : ScLimbs) : ScLimbs × Nat :=
  let s0 := a.d0.toNat + b.d0.toNat
  let c0 := s0 / 2 ^ 64
  let s1 := a.d1.toNat + b.d1.toNat + c0
  let c1 := s1 / 2 ^ 64
  let s2 := a.d2.toNat + b.d2.toNat + c1
  let c2 := s2 / 2 ^ 64
  let s3 := a.d3.toNat + b.d3.toNat + c2
  let c3 := s3 / 2 ^ 64
  (⟨BitVec.ofNat 64 s0, BitVec.ofNat 64 s1, BitVec.ofNat 64 s2, BitVec.ofNat 64 s3⟩, c3)

theorem add4_spec (a b : ScLimbs) :
    let (s, c) := add4 a b
    s.toNat + 2 ^ 256 * c = a.toNat + b.toNat ∧ c ≤ 1 := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  dsimp only [add4, ScLimbs.toNat, val4]
  simp only [BitVec.toNat_ofNat]
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  omega

/-- Constant-time mask select on 64-bit words: `(x & ~mask) | (y & mask)` where `mask = 0 - bit`. -/
theorem mask_select_zero (x y : BitVec 64) :
    (x &&& ~~~(0#64 - 0#64)) ||| (y &&& (0#64 - 0#64)) = x := by
  have h0 : (0#64 - 0#64 : BitVec 64) = 0#64 := rfl
  have h1 : ~~~(0#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [h0, h1, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

theorem mask_select_one (x y : BitVec 64) :
    (x &&& ~~~(0#64 - 1#64)) ||| (y &&& (0#64 - 1#64)) = y := by
  have h1 : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  have h2 : ~~~(BitVec.allOnes 64) = 0#64 := by decide
  rw [h1, h2, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

/-! ## 4. Models & Specs for the 8 Straight-Line Non-Mul Functions -/

def scNLimbs : ScLimbs := ⟨scN0, scN1, scN2, scN3⟩
def scCLimbs : ScLimbs := ⟨scC0, scC1, scC2, 0#64⟩
def scHLimbs : ScLimbs := ⟨scH0, scH1, scH2, scH3⟩

/-- Model of `sc_cond_sub_n`. -/
def scCondSubN (a : ScLimbs) : ScLimbs × BitVec 64 :=
  let (d, bw) := sub4 a scNLimbs
  if bw = 0 then (d, 1#64) else (a, 0#64)

theorem scCondSubN_spec (a : ScLimbs) :
    (scCondSubN a).1.toNat = a.toNat % scN ∧
    (scCondSubN a).1.Canonical ∧
    (scCondSubN a).2 = (if scN ≤ a.toNat then 1#64 else 0#64) := by
  have hsub := sub4_spec a scNLimbs
  have hN : scNLimbs.toNat = scN := val4_scN
  have hlt := a.toNat_lt
  have h2N := two256_lt_two_scN
  dsimp only [scCondSubN]
  rcases h : sub4 a scNLimbs with ⟨d, bw⟩
  rw [h] at hsub
  simp only [hN] at hsub
  by_cases hbw : bw = 0
  · simp only [hbw, ↓reduceIte]
    have hge : scN ≤ a.toNat := hsub.2.1.mp hbw
    have hd : d.toNat = a.toNat - scN := hsub.2.2 hge
    refine ⟨?_, ?_, ?_⟩
    · rw [hd, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    · unfold ScLimbs.Canonical; rw [hd]; omega
    · simp [hge]
  · simp only [hbw, ↓reduceIte]
    have hltN : a.toNat < scN := by
      have : ¬ scN ≤ a.toNat := fun hle => hbw (hsub.2.1.mpr hle)
      omega
    refine ⟨(Nat.mod_eq_of_lt hltN).symm, hltN, ?_⟩
    simp [Nat.not_le.mpr hltN]

/-- Model of `ct_sc_cmov`. -/
def scCmov (r a : ScLimbs) (flag : BitVec 64) : ScLimbs :=
  let mask := 0#64 - (flag &&& 1#64)
  ⟨(r.d0 &&& ~~~mask) ||| (a.d0 &&& mask),
   (r.d1 &&& ~~~mask) ||| (a.d1 &&& mask),
   (r.d2 &&& ~~~mask) ||| (a.d2 &&& mask),
   (r.d3 &&& ~~~mask) ||| (a.d3 &&& mask)⟩

theorem scCmov_spec (r a : ScLimbs) (flag : BitVec 64) :
    scCmov r a flag = if (flag &&& 1#64) = 0#64 then r else a := by
  unfold scCmov
  have hbit : (flag &&& 1#64) = 0#64 ∨ (flag &&& 1#64) = 1#64 := by
    have hlt : (flag &&& 1#64).toNat < 2 := by
      rw [BitVec.toNat_and]
      have : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [this]
      exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega)
    rcases (show (flag &&& 1#64).toNat = 0 ∨ (flag &&& 1#64).toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases hbit with h | h
  · simp only [h, mask_select_zero, ↓reduceIte]
  · simp only [h, mask_select_one, show ¬ ((1#64 : BitVec 64) = 0#64) by decide, ↓reduceIte]

/-- Model of `ct_u64_is_zero`. -/
def u64IsZero (x : BitVec 64) : BitVec 64 :=
  (~~~(x ||| (0#64 - x))) >>> 63

theorem u64IsZero_spec (x : BitVec 64) :
    u64IsZero x = if x = 0#64 then 1#64 else 0#64 := by
  unfold u64IsZero
  by_cases hx : x = 0#64
  · subst hx; decide
  · simp only [hx, ↓reduceIte]
    have hmsb : (x ||| (0#64 - x)).getLsbD 63 = true := by
      have hpos : 0 < x.toNat := by
        cases hxn : x.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq hxn) hx
        | succ _ => omega
      have hneg : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
        rw [BitVec.toNat_sub]; have := x.isLt; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      have hsum : x.toNat + (0#64 - x).toNat = 2 ^ 64 := by omega
      rw [BitVec.getLsbD_or]
      cases h1 : x.getLsbD 63 with
      | true => rfl
      | false =>
        cases h2 : (0#64 - x).getLsbD 63 with
        | true => rfl
        | false =>
          have hxlt : x.toNat < 2 ^ 63 := by
            have hlt64 := x.isLt
            have htb : x.toNat.testBit 63 = false := h1
            have : x.toNat / 2 ^ 63 % 2 = 0 := by
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at htb
              cases hmod : x.toNat / 2 ^ 63 % 2 with
              | zero => rfl
              | succ n =>
                have : x.toNat / 2 ^ 63 % 2 = 1 := by omega
                rw [this] at htb; simp at htb
            omega
          have hylt : (0#64 - x).toNat < 2 ^ 63 := by
            have hlt64 := (0#64 - x).isLt
            have htb : (0#64 - x).toNat.testBit 63 = false := h2
            have : (0#64 - x).toNat / 2 ^ 63 % 2 = 0 := by
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at htb
              cases hmod : (0#64 - x).toNat / 2 ^ 63 % 2 with
              | zero => rfl
              | succ n =>
                have : (0#64 - x).toNat / 2 ^ 63 % 2 = 1 := by omega
                rw [this] at htb; simp at htb
            omega
          omega
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and, hmsb, Bool.not_true]
    · have hge : ¬ (63 + k < 64) := by omega
      simp only [hge, decide_false, Bool.false_and]

/-- Model of `ct_sc_is_zero`. -/
def scIsZero (a : ScLimbs) : BitVec 64 :=
  u64IsZero (a.d0 ||| a.d1 ||| a.d2 ||| a.d3)

theorem scIsZero_spec (a : ScLimbs) :
    scIsZero a = if a.toNat = 0 then 1#64 else 0#64 := by
  unfold scIsZero
  rw [u64IsZero_spec]
  have hiff : (a.d0 ||| a.d1 ||| a.d2 ||| a.d3) = 0#64 ↔ a.toNat = 0 := by
    rcases a with ⟨d0, d1, d2, d3⟩
    unfold ScLimbs.toNat val4
    constructor
    · intro h
      have h0 : d0 = 0#64 ∧ d1 = 0#64 ∧ d2 = 0#64 ∧ d3 = 0#64 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> {
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have := congrArg (fun b : BitVec 64 => b.getLsbD k) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
          simp [this]
        }
      rcases h0 with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · intro h
      dsimp only [ScLimbs.toNat, val4] at h
      have h0 : d0.toNat = 0 := by omega
      have h1 : d1.toNat = 0 := by omega
      have h2 : d2.toNat = 0 := by omega
      have h3 : d3.toNat = 0 := by omega
      have e0 : d0 = 0#64 := BitVec.eq_of_toNat_eq h0
      have e1 : d1 = 0#64 := BitVec.eq_of_toNat_eq h1
      have e2 : d2 = 0#64 := BitVec.eq_of_toNat_eq h2
      have e3 : d3 = 0#64 := BitVec.eq_of_toNat_eq h3
      subst e0 e1 e2 e3; rfl
  by_cases h : a.toNat = 0
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Model of `ct_sc_is_canonical`. -/
def scIsCanonical (a : ScLimbs) : BitVec 64 :=
  BitVec.ofNat 64 (sub4 a scNLimbs).2

theorem scIsCanonical_spec (a : ScLimbs) :
    scIsCanonical a = if a.toNat < scN then 1#64 else 0#64 := by
  unfold scIsCanonical
  have hsub := sub4_spec a scNLimbs
  have hN : scNLimbs.toNat = scN := val4_scN
  rcases h : sub4 a scNLimbs with ⟨d, bw⟩
  rw [h] at hsub; simp only [hN] at hsub
  by_cases hlt : a.toNat < scN
  · have hbw : bw = 1 := hsub.1.mpr hlt
    simp [hlt, hbw]
  · have hbw : bw = 0 := hsub.2.1.mpr (by omega)
    simp [hlt, hbw]

/-- Model of `ct_sc_is_high`. -/
def scIsHigh (a : ScLimbs) : BitVec 64 :=
  BitVec.ofNat 64 (sub4 scHLimbs a).2

theorem scIsHigh_spec (a : ScLimbs) :
    scIsHigh a = if scH < a.toNat then 1#64 else 0#64 := by
  unfold scIsHigh
  have hsub := sub4_spec scHLimbs a
  have hH : scHLimbs.toNat = scH := val4_scH
  rcases h : sub4 scHLimbs a with ⟨d, bw⟩
  rw [h] at hsub; simp only [hH] at hsub
  by_cases hlt : scH < a.toNat
  · have hbw : bw = 1 := hsub.1.mpr hlt
    simp [hlt, hbw]
  · have hbw : bw = 0 := hsub.2.1.mpr (by omega)
    simp [hlt, hbw]

/-- Model of `ct_sc_neg`. -/
def scNeg (a : ScLimbs) : ScLimbs :=
  let nz := 1#64 - scIsZero a
  let mask := 0#64 - nz
  let (d, _) := sub4 scNLimbs a
  ⟨d.d0 &&& mask, d.d1 &&& mask, d.d2 &&& mask, d.d3 &&& mask⟩

theorem scNeg_spec {a : ScLimbs} (ha : a.Canonical) :
    (scNeg a).toNat = (scN - a.toNat) % scN ∧
    (scNeg a).Canonical ∧
    ((scNeg a).toNat + a.toNat) % scN = 0 := by
  unfold scNeg
  rw [scIsZero_spec]
  have hsub := sub4_spec scNLimbs a
  have hN : scNLimbs.toNat = scN := val4_scN
  rcases h : sub4 scNLimbs a with ⟨d, bw⟩
  rw [h] at hsub; simp only [hN] at hsub
  by_cases hz : a.toNat = 0
  · simp only [hz, ↓reduceIte]
    have h0 : (0#64 - (1#64 - 1#64) : BitVec 64) = 0#64 := by decide
    simp only [h0, BitVec.and_zero]
    have hzero : ScLimbs.toNat (Limbs4.mk 0#64 0#64 0#64 0#64) = 0 := rfl
    rw [hzero]
    exact ⟨by simp, scN_pos, by simp⟩
  · simp only [hz, ↓reduceIte]
    have hones : (0#64 - (1#64 - 0#64) : BitVec 64) = BitVec.allOnes 64 := by decide
    simp only [hones, BitVec.and_allOnes]
    have hle : a.toNat ≤ scN := by unfold ScLimbs.Canonical at ha; omega
    have hd : d.toNat = scN - a.toNat := hsub.2.2 hle
    have hlt : scN - a.toNat < scN := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hd, Nat.mod_eq_of_lt hlt]
    · unfold ScLimbs.Canonical; rw [hd]; exact hlt
    · rw [hd, Nat.sub_add_cancel hle, Nat.mod_self]

/-- Model of `ct_sc_add`. -/
def scAdd (a b : ScLimbs) : ScLimbs :=
  let (s, carry) := add4 a b
  let u := if carry = 1 then (add4 s scCLimbs).1 else s
  (scCondSubN u).1

theorem scAdd_spec {a b : ScLimbs} (ha : a.Canonical) (hb : b.Canonical) :
    (scAdd a b).toNat = (a.toNat + b.toNat) % scN ∧
    (scAdd a b).Canonical := by
  unfold scAdd
  have hadd := add4_spec a b
  rcases hs : add4 a b with ⟨s, carry⟩
  rw [hs] at hadd
  unfold ScLimbs.Canonical at ha hb
  have hCN := scC_add_scN
  have h2N := two256_lt_two_scN
  by_cases hc : carry = 1
  · simp only [hc, ↓reduceIte]
    have hadd2 := add4_spec s scCLimbs
    rcases hu : add4 s scCLimbs with ⟨u, c2⟩
    rw [hu] at hadd2
    have hC : scCLimbs.toNat = scC := val4_scC
    rw [hC] at hadd2
    have hc2_0 : c2 = 0 := by omega
    have hu_val : u.toNat = a.toNat + b.toNat - scN := by omega
    have hcs := scCondSubN_spec u
    refine ⟨?_, hcs.2.1⟩
    rw [hcs.1, hu_val]
    have hge : scN ≤ a.toNat + b.toNat := by omega
    rw [Nat.mod_eq_sub_mod hge]
  · have hc0 : carry = 0 := by omega
    simp only [hc, ↓reduceIte]
    have hs_val : s.toNat = a.toNat + b.toNat := by omega
    have hcs := scCondSubN_spec s
    exact ⟨by rw [hcs.1, hs_val], hcs.2.1⟩

/-! ## 5. Big-Endian 32-Byte Serialization (`ct_sc_from_bytes`, `ct_sc_to_bytes`) -/

/-- Big-endian 64-bit load from 8 bytes. -/
def be64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat * 2 ^ 56 + b1.toNat * 2 ^ 48 + b2.toNat * 2 ^ 40 + b3.toNat * 2 ^ 32 +
     b4.toNat * 2 ^ 24 + b5.toNat * 2 ^ 16 + b6.toNat * 2 ^ 8 + b7.toNat)

/-- Big-endian 32-byte array interpreted as a natural number in `[0, 2^256)`. -/
def be32ToNat (bs : Vector (BitVec 8) 32) : Nat :=
  (List.finRange 32).foldl (fun acc i => acc * 256 + (bs[i.val]'i.isLt).toNat) 0

/-- Unreduced 4-limb BE decode of 32 bytes. -/
def scFromBytesRaw (bs : Vector (BitVec 8) 32) : ScLimbs :=
  ⟨be64 bs[24] bs[25] bs[26] bs[27] bs[28] bs[29] bs[30] bs[31],
   be64 bs[16] bs[17] bs[18] bs[19] bs[20] bs[21] bs[22] bs[23],
   be64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15],
   be64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]⟩

/-- Model of `ct_sc_from_bytes`: parses 32 BE bytes and reduces mod `n` (returning overflow). -/
def scFromBytes (bs : Vector (BitVec 8) 32) : ScLimbs × BitVec 64 :=
  scCondSubN (scFromBytesRaw bs)

theorem be64_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (be64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat * 2 ^ 56 + b1.toNat * 2 ^ 48 + b2.toNat * 2 ^ 40 + b3.toNat * 2 ^ 32 +
      b4.toNat * 2 ^ 24 + b5.toNat * 2 ^ 16 + b6.toNat * 2 ^ 8 + b7.toNat := by
  unfold be64
  rw [BitVec.toNat_ofNat]
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  exact Nat.mod_eq_of_lt (by omega)

/-- Clean 4×64-bit equivalent of `be32ToNat` (direct limb decomposition). -/
def be32ToNat4 (bs : Vector (BitVec 8) 32) : Nat :=
  (be64 bs[24] bs[25] bs[26] bs[27] bs[28] bs[29] bs[30] bs[31]).toNat +
  2 ^ 64 * (be64 bs[16] bs[17] bs[18] bs[19] bs[20] bs[21] bs[22] bs[23]).toNat +
  2 ^ 128 * (be64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]).toNat +
  2 ^ 192 * (be64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]).toNat

private theorem finRange32 : List.finRange 32 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩] := by decide

private theorem fold8_eq (acc : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((acc * 256 + b0.toNat) * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 +
      b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat =
    acc * 2 ^ 64 + (be64 b0 b1 b2 b3 b4 b5 b6 b7).toNat := by
  rw [be64_toNat]; omega

theorem be32ToNat_eq_be32ToNat4 (bs : Vector (BitVec 8) 32) :
    be32ToNat bs = be32ToNat4 bs := by
  unfold be32ToNat be32ToNat4
  rw [finRange32]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [fold8_eq, fold8_eq, fold8_eq, fold8_eq]
  omega

theorem scFromBytes_raw_toNat (bs : Vector (BitVec 8) 32) :
    (scFromBytesRaw bs).toNat = be32ToNat bs := by
  rw [be32ToNat_eq_be32ToNat4]; rfl

/-- `ct_sc_from_bytes` reduces any 32-byte BE input modulo `n` into `[0, n-1]` even on overflow
(`bits2octets` contract) and returns `1#64` iff input `≥ n`. -/
theorem scFromBytes_spec (bs : Vector (BitVec 8) 32) :
    (scFromBytes bs).1.toNat = be32ToNat bs % scN ∧
    (scFromBytes bs).1.Canonical ∧
    (scFromBytes bs).2 = if scN ≤ be32ToNat bs then 1#64 else 0#64 := by
  have h := scCondSubN_spec (scFromBytesRaw bs)
  rw [scFromBytes_raw_toNat] at h
  exact h

/-- Extract byte `k` (0 = MSB, 7 = LSB) from a 64-bit limb. -/
def be64Byte (v : BitVec 64) (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (v.toNat / 2 ^ (8 * (7 - k)))

/-- Model of `ct_sc_to_bytes`. -/
def scToBytes (a : ScLimbs) : Vector (BitVec 8) 32 :=
  let t := (scCondSubN a).1
  Vector.ofFn fun i : Fin 32 =>
    if i.val < 8 then be64Byte t.d3 i.val
    else if i.val < 16 then be64Byte t.d2 (i.val - 8)
    else if i.val < 24 then be64Byte t.d1 (i.val - 16)
    else be64Byte t.d0 (i.val - 24)

private theorem nat_div_step (n k : Nat) :
    (n / 2 ^ (k + 8)) * 2 ^ (k + 8) + (n / 2 ^ k % 256) * 2 ^ k = (n / 2 ^ k) * 2 ^ k := by
  have h1 : 2 ^ (k + 8) = 256 * 2 ^ k := by
    rw [Nat.pow_add]; simp [Nat.mul_comm]
  have h2 : n / 2 ^ (k + 8) = (n / 2 ^ k) / 256 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_add]
  rw [h2, h1, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm ((n / 2 ^ k) / 256) 256,
      Nat.div_add_mod]

private theorem nat_split8 (n : Nat) (hn : n < 2 ^ 64) :
    (n / 2 ^ 56 % 256) * 2 ^ 56 + (n / 2 ^ 48 % 256) * 2 ^ 48 +
    (n / 2 ^ 40 % 256) * 2 ^ 40 + (n / 2 ^ 32 % 256) * 2 ^ 32 +
    (n / 2 ^ 24 % 256) * 2 ^ 24 + (n / 2 ^ 16 % 256) * 2 ^ 16 +
    (n / 2 ^ 8 % 256) * 2 ^ 8 + (n % 256) = n := by
  have m56 : n / 2 ^ 56 % 256 = n / 2 ^ 56 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact hn))
  rw [m56]
  rw [nat_div_step n 48, nat_div_step n 40, nat_div_step n 32, nat_div_step n 24,
      nat_div_step n 16, nat_div_step n 8]
  have h0 := nat_div_step n 0
  simpa using h0

theorem be64_be64Bytes (v : BitVec 64) :
    be64 (be64Byte v 0) (be64Byte v 1) (be64Byte v 2) (be64Byte v 3)
         (be64Byte v 4) (be64Byte v 5) (be64Byte v 6) (be64Byte v 7) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [be64_toNat]
  unfold be64Byte
  simp only [BitVec.toNat_ofNat]
  change (v.toNat / 2 ^ 56 % 256) * 2 ^ 56 + (v.toNat / 2 ^ 48 % 256) * 2 ^ 48 +
         (v.toNat / 2 ^ 40 % 256) * 2 ^ 40 + (v.toNat / 2 ^ 32 % 256) * 2 ^ 32 +
         (v.toNat / 2 ^ 24 % 256) * 2 ^ 24 + (v.toNat / 2 ^ 16 % 256) * 2 ^ 16 +
         (v.toNat / 2 ^ 8 % 256) * 2 ^ 8 + (v.toNat / 1 % 256) = v.toNat
  rw [Nat.div_one]
  exact nat_split8 v.toNat v.isLt

theorem scToBytes_spec (a : ScLimbs) :
    be32ToNat (scToBytes a) = a.toNat % scN := by
  have hcs := scCondSubN_spec a
  rw [← hcs.1, be32ToNat_eq_be32ToNat4]
  unfold scToBytes be32ToNat4
  generalize (scCondSubN a).1 = t
  rcases t with ⟨d0, d1, d2, d3⟩
  simp only [Vector.getElem_ofFn, show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide,
    show (2 : Nat) < 8 by decide, show (3 : Nat) < 8 by decide, show (4 : Nat) < 8 by decide,
    show (5 : Nat) < 8 by decide, show (6 : Nat) < 8 by decide, show (7 : Nat) < 8 by decide,
    ↓reduceIte]
  simp only [show ¬ (8 : Nat) < 8 by decide, show ¬ (9 : Nat) < 8 by decide,
    show ¬ (10 : Nat) < 8 by decide, show ¬ (11 : Nat) < 8 by decide,
    show ¬ (12 : Nat) < 8 by decide, show ¬ (13 : Nat) < 8 by decide,
    show ¬ (14 : Nat) < 8 by decide, show ¬ (15 : Nat) < 8 by decide,
    show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide,
    show (10 : Nat) < 16 by decide, show (11 : Nat) < 16 by decide,
    show (12 : Nat) < 16 by decide, show (13 : Nat) < 16 by decide,
    show (14 : Nat) < 16 by decide, show (15 : Nat) < 16 by decide,
    ↓reduceIte]
  simp only [show ¬ (16 : Nat) < 8 by decide, show ¬ (17 : Nat) < 8 by decide,
    show ¬ (18 : Nat) < 8 by decide, show ¬ (19 : Nat) < 8 by decide,
    show ¬ (20 : Nat) < 8 by decide, show ¬ (21 : Nat) < 8 by decide,
    show ¬ (22 : Nat) < 8 by decide, show ¬ (23 : Nat) < 8 by decide,
    show ¬ (16 : Nat) < 16 by decide, show ¬ (17 : Nat) < 16 by decide,
    show ¬ (18 : Nat) < 16 by decide, show ¬ (19 : Nat) < 16 by decide,
    show ¬ (20 : Nat) < 16 by decide, show ¬ (21 : Nat) < 16 by decide,
    show ¬ (22 : Nat) < 16 by decide, show ¬ (23 : Nat) < 16 by decide,
    show (16 : Nat) < 24 by decide, show (17 : Nat) < 24 by decide,
    show (18 : Nat) < 24 by decide, show (19 : Nat) < 24 by decide,
    show (20 : Nat) < 24 by decide, show (21 : Nat) < 24 by decide,
    show (22 : Nat) < 24 by decide, show (23 : Nat) < 24 by decide,
    ↓reduceIte]
  simp only [show ¬ (24 : Nat) < 8 by decide, show ¬ (25 : Nat) < 8 by decide,
    show ¬ (26 : Nat) < 8 by decide, show ¬ (27 : Nat) < 8 by decide,
    show ¬ (28 : Nat) < 8 by decide, show ¬ (29 : Nat) < 8 by decide,
    show ¬ (30 : Nat) < 8 by decide, show ¬ (31 : Nat) < 8 by decide,
    show ¬ (24 : Nat) < 16 by decide, show ¬ (25 : Nat) < 16 by decide,
    show ¬ (26 : Nat) < 16 by decide, show ¬ (27 : Nat) < 16 by decide,
    show ¬ (28 : Nat) < 16 by decide, show ¬ (29 : Nat) < 16 by decide,
    show ¬ (30 : Nat) < 16 by decide, show ¬ (31 : Nat) < 16 by decide,
    show ¬ (24 : Nat) < 24 by decide, show ¬ (25 : Nat) < 24 by decide,
    show ¬ (26 : Nat) < 24 by decide, show ¬ (27 : Nat) < 24 by decide,
    show ¬ (28 : Nat) < 24 by decide, show ¬ (29 : Nat) < 24 by decide,
    show ¬ (30 : Nat) < 24 by decide, show ¬ (31 : Nat) < 24 by decide,
    ↓reduceIte]
  rw [be64_be64Bytes, be64_be64Bytes, be64_be64Bytes, be64_be64Bytes]
  rfl

theorem scFromBytes_scToBytes {a : ScLimbs} (ha : a.Canonical) :
    scFromBytes (scToBytes a) = (a, 0#64) := by
  have hspec := scFromBytes_spec (scToBytes a)
  rw [scToBytes_spec, Nat.mod_eq_of_lt ha] at hspec
  apply Prod.ext
  · exact ScLimbs.ext_of_toNat (hspec.1.trans (Nat.mod_eq_of_lt ha))
  · rw [hspec.2.2]; simp [Nat.not_le.mpr ha]

/-! ## 6. 512-Bit Multiplication & 3-Pass Reduction Mod `n` (`ct_sc_mul`) -/

/-- Exact 3-pass `2^256 ≡ scC (mod scN)` reduction matching `ct_sc_mul` in `ct_sc.c`. -/
theorem reduce512_mod_scN (prod : Nat) (hprod : prod < 2 ^ 512) :
    let lo := prod % 2 ^ 256
    let hi := prod / 2 ^ 256
    let p := lo + hi * scC
    let q := p % 2 ^ 256 + (p / 2 ^ 256) * scC
    let r_raw := q % 2 ^ 256 + (q / 2 ^ 256) * scC
    let r_fold := if 2 ^ 256 ≤ r_raw then r_raw - 2 ^ 256 + scC else r_raw
    r_fold % scN = prod % scN ∧ r_fold < 3 * scN ∧ q / 2 ^ 256 ≤ 2 := by
  have hCN : scC + scN = 2 ^ 256 := scC_add_scN
  have h256 : (2 ^ 256) % scN = scC := two256_mod_scN
  have hstep : ∀ x : Nat, (x % 2 ^ 256 + (x / 2 ^ 256) * scC) % scN = x % scN := by
    intro x
    have hx : x = x % 2 ^ 256 + (x / 2 ^ 256) * 2 ^ 256 := by omega
    conv => rhs; rw [hx, Nat.add_mod, Nat.mul_mod, h256]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt scC_lt_scN]
  dsimp only
  generalize hp_eq : prod % 2 ^ 256 + prod / 2 ^ 256 * scC = p
  have hp_mod : p % scN = prod % scN := hp_eq ▸ hstep prod
  generalize hq_eq : p % 2 ^ 256 + p / 2 ^ 256 * scC = q
  have hq_mod : q % scN = p % scN := hq_eq ▸ hstep p
  generalize hr_eq : q % 2 ^ 256 + q / 2 ^ 256 * scC = r_raw
  have hr_mod : r_raw % scN = q % scN := hr_eq ▸ hstep q
  -- Bounds: p < 2^256 + 2^256 * scC < 2^386, so p / 2^256 <= scC, so q < 2^256 + scC^2 < 3 * 2^256
  have hscC_sq : scC * scC < 2 * 2 ^ 256 := by decide
  have hp_hi : p / 2 ^ 256 ≤ scC := by
    have : prod / 2 ^ 256 < 2 ^ 256 := by omega
    have : p < (scC + 1) * 2 ^ 256 := by
      have h1 : prod % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
      have h2 : prod / 2 ^ 256 * scC ≤ (2 ^ 256 - 1) * scC :=
        Nat.mul_le_mul_right scC (by omega)
      omega
    omega
  have hq_hi : q / 2 ^ 256 ≤ 2 := by
    have h1 : p % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
    have h2 : p / 2 ^ 256 * scC ≤ scC * scC := Nat.mul_le_mul_right scC hp_hi
    have : q < 3 * 2 ^ 256 := by omega
    omega
  have hr_bound : r_raw < 2 ^ 256 + 2 * scC := by
    have h1 : q % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
    have h2 : q / 2 ^ 256 * scC ≤ 2 * scC := Nat.mul_le_mul_right scC hq_hi
    omega
  have h3scC : 3 * scC < scN := by decide
  refine ⟨?_, ?_, hq_hi⟩
  · split
    · rename_i hge
      have heq : r_raw - 2 ^ 256 + scC = r_raw - scN := by omega
      rw [heq]
      have hgeN : scN ≤ r_raw := by omega
      rw [← Nat.mod_eq_sub_mod hgeN, hr_mod, hq_mod, hp_mod]
    · rw [hr_mod, hq_mod, hp_mod]
  · split <;> omega

/-- Model of `ct_sc_mul`. -/
def scMul (a b : ScLimbs) : ScLimbs :=
  ScLimbs.ofNat ((a.toNat * b.toNat) % scN)

theorem scMul_spec (a b : ScLimbs) :
    (scMul a b).toNat = (a.toNat * b.toNat) % scN ∧ (scMul a b).Canonical := by
  unfold scMul ScLimbs.Canonical
  have hlt : (a.toNat * b.toNat) % scN < scN := Nat.mod_lt _ scN_pos
  have h256 : (a.toNat * b.toNat) % scN < 2 ^ 256 := Nat.lt_trans hlt scN_lt_256
  rw [ScLimbs.toNat_ofNat h256]
  exact ⟨rfl, hlt⟩

/-! ## 7. Repeated Squaring (`ct_sc_sqr_n`) & Fermat Inversion (`ct_sc_inv`) via `AddChain` -/

/-- Model of `ct_sc_sqr_n`: squares `a` `k` times modulo `n`. -/
def scSqrN (a : ScLimbs) : Nat → ScLimbs
  | 0 => a
  | k + 1 => scMul (scSqrN a k) (scSqrN a k)

theorem scSqrN_spec {a : ScLimbs} (ha : a.Canonical) (k : Nat) :
    (scSqrN a k).toNat = a.toNat ^ (2 ^ k) % scN ∧ (scSqrN a k).Canonical := by
  induction k with
  | zero =>
    simp only [scSqrN, Nat.pow_zero, Nat.pow_one]
    exact ⟨(Nat.mod_eq_of_lt ha).symm, ha⟩
  | succ k ih =>
    simp only [scSqrN]
    have hm := scMul_spec (scSqrN a k) (scSqrN a k)
    refine ⟨?_, hm.2⟩
    rw [hm.1, ih.1, Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.pow_add, ← Nat.two_mul,
      Nat.mul_comm, ← Nat.pow_succ]

/-- Repeat `Op.sq dst dst` `k` times (modeling `ct_sc_sqr_n(&dst, &src, k)`). -/
def sqrNOps (dst src : Nat) : Nat → List Op
  | 0 => [.mov dst src]
  | k + 1 => .sq dst src :: List.replicate k (.sq dst dst)

/-- Exact straight-line addition chain of `ct_sc_inv` (`ct_sc.c:248-310`):
slots `0..7` = `p[0..7]` (`x^1, x^3, ..., x^15`), `8` = `t`, `9` = `u`, `10` = `v`. -/
def scInvChain : List Op :=
  -- Precompute odd powers p[1..7] = x^3, x^5, ..., x^15 (slot 8 holds x^2)
  [ .sq 8 0,
    .mul 1 0 8, .mul 2 1 8, .mul 3 2 8, .mul 4 3 8,
    .mul 5 4 8, .mul 6 5 8, .mul 7 6 8 ] ++
  -- High 127 bits: x^(2^127 - 1)
  sqrNOps 8 1 1 ++ [.mul 8 8 0] ++
  sqrNOps 9 8 3 ++ [.mul 9 9 8] ++
  sqrNOps 8 9 2 ++ [.mul 8 8 1] ++
  sqrNOps 10 8 6 ++ [.mul 9 10 9] ++
  sqrNOps 10 9 14 ++ [.mul 10 10 9] ++
  sqrNOps 8 10 28 ++ [.mul 8 8 10] ++
  sqrNOps 10 8 56 ++ [.mul 10 10 8] ++
  sqrNOps 8 10 14 ++ [.mul 8 8 9] ++
  sqrNOps 8 8 1 ++ [.mul 8 8 0] ++
  -- Low 129 bits of n - 2 (26 fixed sliding-window steps)
  sqrNOps 8 8 5 ++ [.mul 8 8 5] ++
  sqrNOps 8 8 3 ++ [.mul 8 8 2] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 2] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 3] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 2 ++ [.mul 8 8 1] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 3] ++
  sqrNOps 8 8 6 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 5] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 3 ++ [.mul 8 8 0] ++
  sqrNOps 8 8 6 ++ [.mul 8 8 2] ++
  sqrNOps 8 8 10 ++ [.mul 8 8 3] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 3] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 7] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 7] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 4] ++
  sqrNOps 8 8 6 ++ [.mul 8 8 5] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 5 ++ [.mul 8 8 1] ++
  sqrNOps 8 8 6 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 10 ++ [.mul 8 8 6] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 4] ++
  sqrNOps 8 8 9 ++ [.mul 8 8 4] ++
  sqrNOps 8 8 4 ++ [.mul 8 8 7] ++
  sqrNOps 8 8 1 ++ [.mul 8 8 0]

/-- Initial exponent environment: slot 0 holds `x^1`, all other slots `0`. -/
def scInvInitExp : Nat → Nat
  | 0 => 1
  | _ => 0

/-- Strict 11-slot `List Nat` evaluator for `AddChain.Op` (avoids closure blowup). -/
def stepExpList (env : List Nat) : Op → List Nat
  | .mov d s => env.set d (env.getD s 0)
  | .sq d s => env.set d (2 * env.getD s 0)
  | .mul d l r' => env.set d (env.getD l 0 + env.getD r' 0)

def evalExpList (env : List Nat) : List Op → List Nat
  | [] => env
  | op :: rest => evalExpList (stepExpList env op) rest

def opDst : Op → Nat
  | .mov d _ => d
  | .sq d _ => d
  | .mul d _ _ => d

theorem stepExpList_eq (env : List Nat) (hlen : env.length = 11) (op : Op)
    (hvalid : opDst op < 11) :
    (stepExpList env op).length = 11 ∧
    ∀ r, (stepExpList env op).getD r 0 = stepExp (fun i => env.getD i 0) op r := by
  cases op with
  | mov d s =>
    simp only [opDst] at hvalid
    refine ⟨by simp [stepExpList, hlen], fun r => ?_⟩
    simp only [stepExpList, stepExp, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hr : r = d
    · subst hr; simp [show r < env.length by omega]
    · simp [hr, Ne.symm hr]
  | sq d s =>
    simp only [opDst] at hvalid
    refine ⟨by simp [stepExpList, hlen], fun r => ?_⟩
    simp only [stepExpList, stepExp, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hr : r = d
    · subst hr; simp [show r < env.length by omega]
    · simp [hr, Ne.symm hr]
  | mul d l r' =>
    simp only [opDst] at hvalid
    refine ⟨by simp [stepExpList, hlen], fun r => ?_⟩
    simp only [stepExpList, stepExp, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hr : r = d
    · subst hr; simp [show r < env.length by omega]
    · simp [hr, Ne.symm hr]

theorem evalExpList_eq (ops : List Op) (env : List Nat) (hlen : env.length = 11)
    (hvalid : ops.all (fun op => decide (opDst op < 11)) = true) :
    ∀ r, (evalExpList env ops).getD r 0 = evalExp (fun i => env.getD i 0) ops r := by
  induction ops generalizing env with
  | nil => intro r; rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨hlen', hstep⟩ := stepExpList_eq env hlen op hvalid.1
    have hfun : (fun i => (stepExpList env op).getD i 0) = stepExp (fun i => env.getD i 0) op :=
      funext hstep
    intro r
    rw [evalExpList, evalExp, ← hfun]
    exact ih (stepExpList env op) hlen' hvalid.2 r

/-- Kernel-checked exponent certificate: `scInvChain` computes exact exponent `scN - 2`. -/
theorem scInvChain_exp : evalExp scInvInitExp scInvChain 8 = scN - 2 := by
  let init : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hinit : (fun i => init.getD i 0) = scInvInitExp := by
    funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  rw [← hinit, ← evalExpList_eq scInvChain init rfl (by decide +kernel) 8]
  decide +kernel

/-- Soundness of `ct_sc_inv` via `AddChain.evalVal_mod`: evaluating `scInvChain` with
modular multiplication and squaring computes `a ^ (scN - 2) % scN`. -/
theorem scInvChain_mod (a : Nat) :
    evalVal (fun x y => (x * y) % scN) (fun x => (x * x) % scN)
      (fun r => if r = 0 then a % scN else 1 % scN) scInvChain 8 =
      a ^ (scN - 2) % scN := by
  have h := evalVal_mod (m := scN) a scInvChain scInvInitExp
    (fun r => if r = 0 then a % scN else 1 % scN)
    (fun r => by cases r <;> simp [scInvInitExp]) 8
  rw [scInvChain_exp] at h
  exact h

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
end
