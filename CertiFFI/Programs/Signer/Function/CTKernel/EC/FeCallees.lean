/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Spec
public import CertiFFI.Card.Walk.OpStep

/-!
# Phase 2 EC Callee Contract Bundle (`ct_fe_*` and internal `ct_ec_*`)

Defines the `Fp := Fin secpP` projections (`feToFp`, `GejVal.toJacPt`,
`GeVal.toAffPt`) and the `Region.Contract` specifications for all 8 `ct_fe_*` callees
consumed by `ct_ec.c`:
`ct_fe_cmov`, `ct_fe_is_zero`, `ct_fe_add`, `ct_fe_sub`, `ct_fe_mul`, `ct_fe_sqr`,
`ct_fe_inv`, `ct_fe_norm`, plus the internal EC callee contracts (`ct_ge_cmov`,
`ct_gej_cmov`, `ct_table_select`, `ct_gej_double`, `ct_gej_add_ge`).

Each contract:
- preserves AAPCS64 callee-saved registers (`CalleeSavedEq`),
- frames all memory outside both the callee's output slot (`InRange`) and its stack
  scratch frame below `SP_EL0` (`InStackScratch`),
- requires and/or preserves canonical field limbs (`FeCanonical` / `GeCanonical` /
  `GejCanonical`) matching `ct_fe.c` and `FE/Spec.lean`, and
- is parameterized by a total-correctness entry precondition (`Pre`) covering mapped
  writable destination memory, 16B-aligned mapped stack room, and (for `ct_table_select`)
  `.rodata` table residency.
-/

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open KitMem
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

/-! ## `Fp` and Curve-Point Projections -/

/-- Canonical prime field carrier for secp256k1 (`0 ≤ x < secpP`). -/
abbrev Fp : Type := Fin secpP

theorem secpP_pos : 0 < secpP := by decide

/-- Project a 4-limb 256-bit word representation to its residue mod `secpP`. -/
def feToFp (v : Limbs4) : Fp :=
  ⟨v.val % secpP, Nat.mod_lt _ secpP_pos⟩

/-- Project a Jacobian memory value `GejVal` to `WeierstrassJac.JacPt Fp`. -/
def GejVal.toJacPt (g : GejVal) : JacPt Fp :=
  { x := feToFp g.x, y := feToFp g.y, z := feToFp g.z }

/-- Project an affine memory value `GeVal` to `WeierstrassJac.AffPt Fp`.
Follows `ct_ec.c`: `inf` flag is `g.inf &&& 1#64` (1 = infinity, 0 = finite). -/
def GeVal.toAffPt (g : GeVal) : AffPt Fp :=
  if (g.inf &&& 1#64) == 1#64 then .inf else .pt (feToFp g.x) (feToFp g.y)

theorem feCmovVal_toFp (r a : Limbs4) (flag : BitVec 64) :
    feToFp (feCmovVal r a flag) =
      if (flag &&& 1#64) == 1#64 then feToFp a else feToFp r := by
  unfold feCmovVal
  split <;> rfl

theorem gejCmovVal_toJacPt (r a : GejVal) (flag : BitVec 64) :
    (gejCmovVal r a flag).toJacPt =
      if (flag &&& 1#64) == 1#64 then a.toJacPt else r.toJacPt := by
  unfold gejCmovVal
  split <;> rfl

theorem geCmovVal_toAffPt (r a : GeVal) (flag : BitVec 64) :
    (geCmovVal r a flag).toAffPt =
      if (flag &&& 1#64) == 1#64 then a.toAffPt else r.toAffPt := by
  unfold geCmovVal
  split <;> rfl

/-! ## `ct_fe_*` Callee Contract Bundle -/

/-- Entry addresses of the 8 `ct_fe_*` callees invoked by `ct_ec.c`. -/
structure FeAddrs where
  cmov : BitVec 64
  isZero : BitVec 64
  add : BitVec 64
  sub : BitVec 64
  mul : BitVec 64
  sqr : BitVec 64
  inv : BitVec 64
  norm : BitVec 64

/-- Stack scratch depths (bytes below `SP_EL0` at call entry) for the 8 `ct_fe_*` callees. -/
structure FeStacks where
  cmov : Nat
  isZero : Nat
  add : Nat
  sub : Nat
  mul : Nat
  sqr : Nat
  inv : Nat
  norm : Nat

/-- Total-correctness entry preconditions (mapped writable dst, 16B-aligned stack room, etc.)
for each of the 8 `ct_fe_*` callees. -/
structure FePres where
  cmov : BitVec 64 → BitVec 64 → State → Prop
  isZero : BitVec 64 → State → Prop
  add : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop
  sub : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop
  mul : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop
  sqr : BitVec 64 → BitVec 64 → State → Prop
  inv : BitVec 64 → BitVec 64 → State → Prop
  norm : BitVec 64 → State → Prop

/-- `ct_fe_is_zero(const fe_t *a) -> uint64_t`:
returns `x0 = 1` if `a.val % secpP = 0`, else `0`; preserves callee-saved regs and all
memory outside its stack scratch frame `[SP_EL0 - stackDepth, SP_EL0)`. -/
def FeIsZeroCalleeContract (E : Env) (feIsZeroPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feIsZeroPC retPC
      (fun s =>
        s = s0 ∧
        Pre aPtr s ∧
        gprAt s 0 = aPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a)
      (fun t =>
        gprAt t 0 = (if a.val % secpP == 0 then 1#64 else 0#64) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_add(fe_t *r, const fe_t *a, const fe_t *b)`:
for canonical inputs `a, b < secpP`, writes canonical `out` at `rPtr` with
`out.val % secpP = (a.val + b.val) % secpP`. -/
def FeAddCalleeContract (E : Env) (feAddPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop),
    FeCanonical a → FeCanonical b →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feAddPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr bPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = bPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a ∧ FeMemAt s bPtr b)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          out.val % secpP = (a.val + b.val) % secpP) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_sub(fe_t *r, const fe_t *a, const fe_t *b)`:
for canonical inputs `a, b < secpP`, writes canonical `out` at `rPtr` with
`(out.val + b.val) % secpP = a.val % secpP`. -/
def FeSubCalleeContract (E : Env) (feSubPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop),
    FeCanonical a → FeCanonical b →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feSubPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr bPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = bPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a ∧ FeMemAt s bPtr b)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          (out.val + b.val) % secpP = a.val % secpP) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_mul(fe_t *r, const fe_t *a, const fe_t *b)`:
writes canonical `out` at `rPtr` with `out.val % secpP = (a.val * b.val) % secpP`. -/
def FeMulCalleeContract (E : Env) (feMulPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feMulPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr bPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = bPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a ∧ FeMemAt s bPtr b)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          out.val % secpP = (a.val * b.val) % secpP) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_sqr(fe_t *r, const fe_t *a)`:
writes canonical `out` at `rPtr` with `out.val % secpP = (a.val * a.val) % secpP`. -/
def FeSqrCalleeContract (E : Env) (feSqrPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feSqrPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          out.val % secpP = (a.val * a.val) % secpP) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_inv(fe_t *r, const fe_t *a)`:
writes canonical `out` at `rPtr` with `a % p = 0 → out % p = 0` and
`a % p ≠ 0 → (a * out) % p = 1`. -/
def FeInvCalleeContract (E : Env) (feInvPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feInvPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s aPtr a)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          (a.val % secpP = 0 → out.val % secpP = 0) ∧
          (a.val % secpP ≠ 0 → (a.val * out.val) % secpP = 1)) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_fe_norm(fe_t *r)`:
normalizes `r` in place to canonical `< secpP` preserving its residue mod `secpP`. -/
def FeNormCalleeContract (E : Env) (feNormPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feNormPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr s ∧
        gprAt s 0 = rPtr ∧
        gprAt s 30 = retPC ∧
        FeMemAt s rPtr a)
      (fun t =>
        (∃ out : Limbs4,
          FeMemAt t rPtr out ∧
          FeCanonical out ∧
          out.val % secpP = a.val % secpP) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- Complete `ct_fe_*` callee contract bundle consumed by `ct_ec.c` proofs. -/
structure FeCallees (E : Env) (addrs : FeAddrs) (stacks : FeStacks) (pres : FePres) : Prop where
  cmov : FeCmovCalleeContract E addrs.cmov stacks.cmov pres.cmov
  isZero : FeIsZeroCalleeContract E addrs.isZero stacks.isZero pres.isZero
  add : FeAddCalleeContract E addrs.add stacks.add pres.add
  sub : FeSubCalleeContract E addrs.sub stacks.sub pres.sub
  mul : FeMulCalleeContract E addrs.mul stacks.mul pres.mul
  sqr : FeSqrCalleeContract E addrs.sqr stacks.sqr pres.sqr
  inv : FeInvCalleeContract E addrs.inv stacks.inv pres.inv
  norm : FeNormCalleeContract E addrs.norm stacks.norm pres.norm

/-! ## Internal EC Callee Contracts (for hierarchical composition) -/

/-- `ct_gej_cmov(gej_t *r, const gej_t *a, uint64_t flag)` contract. -/
def GejCmovCalleeContract (E : Env) (gejCmovPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr flag : BitVec 64) (r a : GejVal) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 96 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E gejCmovPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = flag ∧
        gprAt s 30 = retPC ∧
        GejMemAt s rPtr r ∧ GejMemAt s aPtr a)
      (fun t =>
        GejMemAt t rPtr (gejCmovVal r a flag) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_ge_cmov(ge_t *r, const ge_t *a, uint64_t flag)` contract. -/
def GeCmovCalleeContract (E : Env) (geCmovPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr flag : BitVec 64) (r a : GeVal) (P : BitVec 64 → Prop),
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 72 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E geCmovPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = flag ∧
        gprAt s 30 = retPC ∧
        GeMemAt s rPtr r ∧ GeMemAt s aPtr a)
      (fun t =>
        GeMemAt t rPtr (geCmovVal r a flag) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_table_select(ge_t *out, uint64_t idx)` contract (for `idx < 16`).
`Pre outPtr s` includes `.rodata` residency of `CT_G_TABLE` plus mapped writable `outPtr` and stack. -/
def TableSelectCalleeContract (E : Env) (tableSelectPC : BitVec 64) (tbl : Nat → GeVal)
    (stackDepth : Nat) (Pre : BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC outPtr idx : BitVec 64) (P : BitVec 64 → Prop),
    idx.toNat < 16 →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange outPtr 72 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E tableSelectPC retPC
      (fun s =>
        s = s0 ∧
        Pre outPtr s ∧
        gprAt s 0 = outPtr ∧ gprAt s 1 = idx ∧
        gprAt s 30 = retPC)
      (fun t =>
        GeMemAt t outPtr (tbl idx.toNat) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_gej_double(gej_t *r, const gej_t *a)` contract in terms of `WeierstrassJac.jacDouble`,
preserving canonical Jacobian coordinates (`GejCanonical`). -/
def GejDoubleCalleeContract (E : Env) (gejDoublePC : BitVec 64) [FL : FieldLaw Fp]
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr : BitVec 64) (a : GejVal) (P : BitVec 64 → Prop),
    GejCanonical a →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 96 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E gejDoublePC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧
        gprAt s 30 = retPC ∧
        GejMemAt s aPtr a)
      (fun t =>
        (∃ out : GejVal,
          GejMemAt t rPtr out ∧
          GejCanonical out ∧
          out.toJacPt = jacDouble a.toJacPt) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- `ct_gej_add_ge(gej_t *r, const gej_t *a, const ge_t *b)` contract in terms of `affAdd`,
requiring and preserving canonical coordinates (`GejCanonical` / `GeCanonical`). -/
def GejAddGeCalleeContract (E : Env) (gejAddGePC : BitVec 64) [FL : FieldLaw Fp]
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr bPtr : BitVec 64) (a : GejVal) (b : GeVal) (P : BitVec 64 → Prop),
    GejCanonical a → GeCanonical b →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 96 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E gejAddGePC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr bPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = bPtr ∧
        gprAt s 30 = retPC ∧
        GejMemAt s aPtr a ∧ GeMemAt s bPtr b)
      (fun t =>
        (∃ out : GejVal,
          GejMemAt t rPtr out ∧
          GejCanonical out ∧
          out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
