/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.Limbs4
public import CertiFFI.Math.PseudoMersenne256
public import CertiFFI.Card.Walk.AddChain
public import CertiFFI.Card.Walk.WriteU

/-! Secp256k1 field specification and memory predicates for D2902/D2903 `ct_fe.c`
(`p = 2^256 - 2^32 - 977`, 4x64 LE canonical limbs).
Instantiates the generic `CertiFFI.Math.PseudoMersenne256` library at `c = 0x1000003D1`,
proves the exact 255-sqr + 15-mul Fermat inversion chain (`feInvChain`) via `AddChain.evalVal_mod`,
and defines `Word64At`, `FeMemAt`, and `Bytes32MemAt` matching `WritePost.bytes`. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Math.PseudoMersenne256
open CertiFFI.Card.Walk.AddChain
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

/-! ### 1. Secp256k1 field constants and instantiated operations -/

/-- `2^256 - p = 2^32 + 977 = 0x1000003D1`. -/
def feC : Nat := 0x1000003D1

/-- Secp256k1 field prime `p = 2^256 - 2^32 - 977`. -/
def feP : Nat := modulus feC

theorem feC_lt34 : feC < 2^34 := by decide
theorem feP_add_feC : feP + feC = 2^256 := modulus_add_c feC_lt34
theorem feP_pos : 0 < feP := modulus_pos feC_lt34

abbrev FeCanonical (a : Limbs4) : Prop := Canonical feC a

abbrev feNorm (r : Limbs4) : Limbs4 := norm feC r
abbrev feIsZero (a : Limbs4) : BitVec 64 := isZeroMod feC a
abbrev feAdd (a b : Limbs4) : Limbs4 := addMod feC a b
abbrev feSub (a b : Limbs4) : Limbs4 := subMod feC a b
abbrev feNeg (a : Limbs4) : Limbs4 := negMod feC a
abbrev feMul (a b : Limbs4) : Limbs4 := mulMod feC a b
abbrev feMulLimbs (a b : Limbs4) : Limbs4 := reduce512Limbs feC (mul4x4 a b).1 (mul4x4 a b).2
abbrev feSqr (a : Limbs4) : Limbs4 := sqrMod feC a
abbrev feSqrN (a : Limbs4) (n : Nat) : Limbs4 := sqrNMod feC a n
abbrev feFromBytes (b : Nat → BitVec 8) : Limbs4 := fromBytesMod feC b
abbrev feToBytes (a : Limbs4) (i : Nat) : BitVec 8 := toBytesMod feC a i

theorem feNorm_val (r : Limbs4) : (feNorm r).val = r.val % feP := norm_val feC_lt34 r
theorem feNorm_canonical (r : Limbs4) : FeCanonical (feNorm r) := norm_canonical feC_lt34 r
theorem feIsZero_spec (a : Limbs4) : feIsZero a = if a.val % feP = 0 then 1#64 else 0#64 :=
  isZeroMod_spec feC_lt34 a
theorem feAdd_val {a b : Limbs4} (ha : FeCanonical a) (hb : FeCanonical b) :
    (feAdd a b).val = (a.val + b.val) % feP := addMod_val feC_lt34 ha hb
theorem feAdd_canonical (a b : Limbs4) : FeCanonical (feAdd a b) := addMod_canonical feC_lt34 a b
theorem feSub_val {a b : Limbs4} (ha : FeCanonical a) (hb : FeCanonical b) :
    (feSub a b).val = (a.val + feP - b.val) % feP := subMod_val feC_lt34 ha hb
theorem feSub_canonical (a b : Limbs4) : FeCanonical (feSub a b) := subMod_canonical feC_lt34 a b
theorem feNeg_val {a : Limbs4} (ha : FeCanonical a) : (feNeg a).val = (feP - a.val) % feP :=
  negMod_val feC_lt34 ha
theorem feNeg_canonical (a : Limbs4) : FeCanonical (feNeg a) := negMod_canonical feC_lt34 a
theorem feMul_val (a b : Limbs4) : (feMul a b).val = (a.val * b.val) % feP := mulMod_val feC_lt34 a b
theorem feMul_canonical (a b : Limbs4) : FeCanonical (feMul a b) := mulMod_canonical feC_lt34 a b
theorem feMulLimbs_val (a b : Limbs4) : (feMulLimbs a b).val = (a.val * b.val) % feP :=
  mulModLimbs_val feC_lt34 a b
theorem feMulLimbs_canonical (a b : Limbs4) : FeCanonical (feMulLimbs a b) :=
  mulModLimbs_canonical feC_lt34 a b
theorem feSqr_val (a : Limbs4) : (feSqr a).val = (a.val * a.val) % feP := sqrMod_val feC_lt34 a
theorem feSqr_canonical (a : Limbs4) : FeCanonical (feSqr a) := sqrMod_canonical feC_lt34 a
theorem feSqrN_val (a : Limbs4) (n : Nat) : (feSqrN a n).val % feP = a.val ^ (2^n) % feP :=
  sqrNMod_val feC_lt34 a n
theorem feFromBytes_canonical (b : Nat → BitVec 8) : FeCanonical (feFromBytes b) :=
  fromBytesMod_canonical feC_lt34 b
theorem feFromBytes_feToBytes {a : Limbs4} (ha : FeCanonical a) :
    feFromBytes (feToBytes a) = a := fromBytesMod_toBytesMod feC_lt34 ha

/-! ### 2. Fermat inversion addition chain (`ct_fe_inv`) -/

/-- `n` consecutive squarings into `dst` starting from `src`. -/
def sqN (dst src : Nat) : Nat → List Op
  | 0 => [.mov dst src]
  | 1 => [.sq dst src]
  | n + 1 => .sq dst src :: List.replicate n (.sq dst dst)

/-- Exact addition chain of `ct_fe_inv` in `ct_fe.c` (slots: `0=a, 1=x2, 2=x3, 3=x22, 4=t1, 5=t2, 6=t3`). -/
def feInvChain : List Op :=
  sqN 1 0 1   ++ [.mul 1 1 0] ++
  sqN 2 1 1   ++ [.mul 2 2 0] ++
  sqN 4 2 3   ++ [.mul 4 4 2] ++
  sqN 4 4 3   ++ [.mul 4 4 2] ++
  sqN 4 4 2   ++ [.mul 4 4 1] ++
  sqN 3 4 11  ++ [.mul 3 3 4] ++
  sqN 5 3 22  ++ [.mul 5 5 3] ++
  sqN 4 5 44  ++ [.mul 4 4 5] ++
  sqN 6 4 88  ++ [.mul 4 6 4] ++
  sqN 4 4 44  ++ [.mul 4 4 5] ++
  sqN 4 4 3   ++ [.mul 4 4 2] ++
  sqN 4 4 23  ++ [.mul 4 4 3] ++
  sqN 4 4 5   ++ [.mul 4 4 0] ++
  sqN 4 4 3   ++ [.mul 4 4 1] ++
  sqN 4 4 2   ++ [.mul 4 4 0]

theorem feInvChain_exp :
    evalExp (fun r => if r = 0 then 1 else 0) feInvChain 4 = feP - 2 := by
  decide +kernel

theorem feInvChain_mod (a : Nat) :
    evalVal (fun x y => (x * y) % feP) (fun x => (x * x) % feP)
      (fun r => if r = 0 then a % feP else 1 % feP) feInvChain 4 =
    a ^ (feP - 2) % feP := by
  have h := evalVal_mod (m := feP) a feInvChain
    (fun r => if r = 0 then 1 else 0)
    (fun r => if r = 0 then a % feP else 1 % feP)
    (fun r => by split <;> simp) 4
  rw [feInvChain_exp] at h
  exact h

/-! ### 3. EL0 memory predicates matching `WritePost.bytes` / `LoadPost` -/

/-- An 8-byte little-endian 64-bit word stored at `va` in EL0 memory of state `s`. -/
def Word64At (s : State) (va : BitVec 64) (v : BitVec 64) : Prop :=
  ∀ j < 8, el0ReadByte? s (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)

/-- A 32-byte `fe_t` (`4 x uint64_t` LE) stored at `ptr` in EL0 memory of state `s`. -/
def FeMemAt (s : State) (ptr : BitVec 64) (x : Limbs4) : Prop :=
  Word64At s ptr x.d0 ∧
  Word64At s (ptr + 8#64) x.d1 ∧
  Word64At s (ptr + 16#64) x.d2 ∧
  Word64At s (ptr + 24#64) x.d3

/-- A 32-byte array stored at `ptr` in EL0 memory of state `s`. -/
def Bytes32MemAt (s : State) (ptr : BitVec 64) (b : Nat → BitVec 8) : Prop :=
  ∀ j < 32, el0ReadByte? s (ptr + BitVec.ofNat 64 j) = some (b j)

theorem Word64At.mono {s t : State} {va v : BitVec 64}
    (h : Word64At s va v)
    (heq : ∀ j < 8, el0ReadByte? t (va + BitVec.ofNat 64 j) = el0ReadByte? s (va + BitVec.ofNat 64 j)) :
    Word64At t va v := fun j hj => (heq j hj).trans (h j hj)

theorem FeMemAt.mono {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (h : FeMemAt s ptr x)
    (heq : ∀ j < 32, el0ReadByte? t (ptr + BitVec.ofNat 64 j) = el0ReadByte? s (ptr + BitVec.ofNat 64 j)) :
    FeMemAt t ptr x := by
  refine ⟨h.1.mono (fun j hj => heq j (by omega)),
          h.2.1.mono (fun j hj => ?_),
          h.2.2.1.mono (fun j hj => ?_),
          h.2.2.2.mono (fun j hj => ?_)⟩
  · have := heq (8 + j) (by omega)
    simpa [BitVec.add_assoc, BitVec.ofNat_add] using this
  · have := heq (16 + j) (by omega)
    simpa [BitVec.add_assoc, BitVec.ofNat_add] using this
  · have := heq (24 + j) (by omega)
    simpa [BitVec.add_assoc, BitVec.ofNat_add] using this

theorem Bytes32MemAt.mono {s t : State} {ptr : BitVec 64} {b : Nat → BitVec 8}
    (h : Bytes32MemAt s ptr b)
    (heq : ∀ j < 32, el0ReadByte? t (ptr + BitVec.ofNat 64 j) = el0ReadByte? s (ptr + BitVec.ofNat 64 j)) :
    Bytes32MemAt t ptr b := fun j hj => (heq j hj).trans (h j hj)

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
