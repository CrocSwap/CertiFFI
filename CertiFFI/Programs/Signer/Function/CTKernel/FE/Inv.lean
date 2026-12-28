/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeInvWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Immediate

/-! Binary-to-math functional correctness contract for `ct_fe_inv` (127w straight-line,
30 `bl` calls: 2 `ct_fe_sqr`, 13 `ct_fe_sqr_n`, 15 `ct_fe_mul`, 224B local stack frame `[sp1, sp1 + 224)`, 368B including callees).
Joins generated `CtFeInvWalk` with `FE.Spec.{feInvChain, feInvChain_mod, FeMemAt}` so the output
`Limbs4` at `rPtr` satisfies `res.val = a.val ^ (feP - 2) % feP ∧ FeCanonical res`. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.RegionLoop
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.AddChain
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeInvWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

/-! ### 1. Pure addition-chain math bridge (`Limbs4` ↔ `feInvChain_mod`) -/

/-- Execute an addition chain on a `Limbs4` slot file using `feMul` and `feSqr`. -/
def evalLimbs (env : Nat → Limbs4) (ops : List AddChain.Op) : Nat → Limbs4 :=
  AddChain.evalVal feMul feSqr env ops

theorem evalLimbs_append (env : Nat → Limbs4) (xs ys : List AddChain.Op) :
    evalLimbs env (xs ++ ys) = evalLimbs (evalLimbs env xs) ys := by
  induction xs generalizing env with
  | nil => rfl
  | cons op rest ih => exact ih _

private theorem feSqrN_zero (x : Limbs4) : feSqrN x 0 = x := rfl
private theorem feSqrN_succ (x : Limbs4) (k : Nat) : feSqrN x (k + 1) = feSqrN (feSqr x) k := rfl

theorem evalLimbs_replicate_sq (env : Nat → Limbs4) (dst : Nat) (k : Nat) :
    ∀ r, evalLimbs env (List.replicate k (.sq dst dst)) r =
      if r = dst then feSqrN (env dst) k else env r := by
  induction k generalizing env with
  | zero =>
    intro r; by_cases hr : r = dst
    · subst hr; simp only [↓reduceIte, feSqrN_zero]; rfl
    · simp only [hr, ↓reduceIte]; rfl
  | succ k ih =>
    intro r
    change evalLimbs (AddChain.stepVal feMul feSqr env (.sq dst dst)) (List.replicate k (.sq dst dst)) r = _
    rw [ih]
    by_cases hr : r = dst
    · subst hr; simp only [↓reduceIte, AddChain.stepVal, feSqrN_succ]
    · simp only [hr, ↓reduceIte, AddChain.stepVal]

theorem evalLimbs_sqN (env : Nat → Limbs4) (dst src : Nat) (k : Nat) (hk : 1 ≤ k) :
    ∀ r, evalLimbs env (sqN dst src k) r =
      if r = dst then feSqrN (env src) k else env r := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      intro r; by_cases hr : r = dst
      · subst hr; simp only [sqN, evalLimbs, AddChain.evalVal, AddChain.stepVal, ↓reduceIte, feSqrN_succ, feSqrN_zero]
      · simp only [sqN, evalLimbs, AddChain.evalVal, AddChain.stepVal, hr, ↓reduceIte]
    | succ m' =>
      intro r
      change evalLimbs (AddChain.stepVal feMul feSqr env (.sq dst src))
        (List.replicate (m' + 1) (.sq dst dst)) r = _
      rw [evalLimbs_replicate_sq]
      by_cases hr : r = dst
      · subst hr; simp only [↓reduceIte, AddChain.stepVal, feSqrN_succ]
      · simp only [hr, ↓reduceIte, AddChain.stepVal]

private theorem evalVal_map_mod {α : Type} (toVal : α → Nat) {m : Nat}
    {fMul : α → α → α} {fSqr : α → α}
    (hMul : ∀ x y, toVal (fMul x y) % m = (toVal x * toVal y) % m)
    (hSqr : ∀ x, toVal (fSqr x) % m = (toVal x * toVal x) % m)
    (env : Nat → α) (ops : List AddChain.Op) :
    ∀ r, toVal (AddChain.evalVal fMul fSqr env ops r) % m =
      AddChain.evalVal (fun x y => (x * y) % m) (fun x => (x * x) % m)
        (fun k => toVal (env k) % m) ops r := by
  induction ops generalizing env with
  | nil => intro r; rfl
  | cons op rest ih =>
    intro r
    dsimp only [AddChain.evalVal]
    rw [ih]
    have hstep : (fun k => toVal (AddChain.stepVal fMul fSqr env op k) % m) =
        AddChain.stepVal (fun x y => (x * y) % m) (fun x => (x * x) % m)
          (fun k => toVal (env k) % m) op := by
      funext k
      cases op with
      | mov d s => dsimp only [AddChain.stepVal]; by_cases hk : k = d <;> simp only [hk, ↓reduceIte]
      | sq d s =>
        dsimp only [AddChain.stepVal]; by_cases hk : k = d
        · simp only [hk, ↓reduceIte]; rw [hSqr, Nat.mul_mod]
        · simp only [hk, ↓reduceIte]
      | mul d l r' =>
        dsimp only [AddChain.stepVal]; by_cases hk : k = d
        · simp only [hk, ↓reduceIte]; rw [hMul, Nat.mul_mod]
        · simp only [hk, ↓reduceIte]
    rw [hstep]

theorem evalLimbs_val_mod (env : Nat → Limbs4) (ops : List AddChain.Op) :
    ∀ r, (evalLimbs env ops r).val % feP =
      AddChain.evalVal (fun x y => (x * y) % feP) (fun x => (x * x) % feP)
        (fun k => (env k).val % feP) ops r :=
  evalVal_map_mod Limbs4.val (fun x y => by rw [feMul_val, Nat.mod_mod]) (fun x => by rw [feSqr_val, Nat.mod_mod]) env ops

/-- Pure `Limbs4` result of `ct_fe_inv` matching `FE.Spec.feInvChain`. -/
def feInvLimbs (a : Limbs4) : Limbs4 :=
  evalLimbs (fun r => if r = 0 then a else ⟨1#64, 0#64, 0#64, 0#64⟩) feInvChain 4



/-! ### 2. Listing static facts and stack/slot model -/

private theorem inv_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem inv_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt inv_checked hi

private theorem inv_cont {i : Nat} (hi : i < 126) : Continues (words i) := by
  have f := inv_facts (Nat.lt_trans hi (by decide : 126 < count))
  have hplain : tlsDest (listing.op i) = none ∧
      protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
    have hchk : (List.range 126).all (fun k =>
        (tlsDest (listing.op k) == none) &&
        (protectedLocs (listing.op k) == rebuildAvoid ++ fpLocs ++ btLocs)) = true := by
      decide +kernel
    have hmem : i ∈ List.range 126 := List.mem_range.mpr hi
    have hb := List.all_eq_true.mp hchk i hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact hb
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [hplain.1, hplain.2] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem inv_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem setIfInBounds_ne_inv (g : Vector (BitVec 64) 31) {d i : Nat}
    (hi : i < 31) (hne : i ≠ d) (v : BitVec 64) :
    (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

/-- Transitive stack + operand access bundle for `ct_fe_inv`:
368B stack budget `[sp1 - 144, sp1 + 224)` (= 144B `ct_fe_sqr_n` callee + 224B own frame)
plus `FeReadAccess` on `aPtr` and `FeReadAccess`/`FeWriteAccess` on `rPtr`. -/
structure InvAccess (E : Env) (s : State) (rPtr aPtr sp1 : BitVec 64) : Prop where
  budget : CalleeFrame.StackBudget E s (sp1 - 144#64) 368
  aRead : FeReadAccess s aPtr
  rRead : FeReadAccess s rPtr
  rWrite : FeWriteAccess E s rPtr

theorem InvAccess.carry {E : Env} {s t : State} {rPtr aPtr sp1 : BitVec 64}
    (h : InvAccess E s rPtr aPtr sp1) (w : Walks (seeReset s) (seeReset t)) :
    InvAccess E t rPtr aPtr sp1 :=
  ⟨h.budget.carry w, h.aRead.carry w, h.rRead.carry w, h.rWrite.carry w⟩

theorem InvAccess.own {E : Env} {s : State} {rPtr aPtr sp1 : BitVec 64}
    (h : InvAccess E s rPtr aPtr sp1) : CalleeFrame.StackBudget E s sp1 224 :=
  h.budget.own (calleeDepth := 144) (ownFrame := 224) (by decide)

private theorem inv_own_not_foot {sp1 q : BitVec 64}
    (h : ¬ InFoot (sp1 - 144#64) 368 q) : ¬ InFoot sp1 224 q := by
  have heq : sp1 - 144#64 + BitVec.ofNat 64 144 = sp1 := by bv_omega
  rw [← heq]
  exact CalleeFrame.disj_sub_window (by decide : 144 + 224 ≤ 368) h

/-- Address of slot `k ∈ 0..6` (`0 = aPtr`, `1 = sp1+160`, `2 = sp1+128`, `3 = sp1+96`,
`4 = sp1+64`, `5 = sp1+32`, `6 = sp1`). -/
def invSlotPtr (aPtr sp1 : BitVec 64) : Nat → BitVec 64
  | 0 => aPtr
  | 1 => sp1 + 160#64
  | 2 => sp1 + 128#64
  | 3 => sp1 + 96#64
  | 4 => sp1 + 64#64
  | 5 => sp1 + 32#64
  | _ => sp1

private theorem invSlotPtr_low {aPtr sp1 : BitVec 64} (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hsLow : sp1.toNat + 224 ≤ 2 ^ 55) {k : Nat} (hk : k < 7) :
    (invSlotPtr aPtr sp1 k).toNat + 32 ≤ 2 ^ 55 := by
  match k, hk with
  | 0, _ => exact haLow
  | 1, _ => change (sp1 + 160#64).toNat + 32 ≤ 2 ^ 55; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | 2, _ => change (sp1 + 128#64).toNat + 32 ≤ 2 ^ 55; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | 3, _ => change (sp1 + 96#64).toNat + 32 ≤ 2 ^ 55; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | 4, _ => change (sp1 + 64#64).toNat + 32 ≤ 2 ^ 55; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | 5, _ => change (sp1 + 32#64).toNat + 32 ≤ 2 ^ 55; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | 6, _ => change sp1.toNat + 32 ≤ 2 ^ 55; omega
  | _ + 7, h => omega

/-- Persistent frame held across all 30 calls of `ct_fe_inv`. -/
structure InvFrame (E : Env) (rPtr aPtr sp1 : BitVec 64) (s₀ s : State) : Prop where
  x19 : s.regs.gpr[19] = aPtr
  x20 : s.regs.gpr[20] = rPtr
  x29 : s.regs.gpr[29] = sp1 + 192#64
  sp : s.regs.SP_EL0 = sp1
  callee : ∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]
  w29 : Word64At s (sp1 + 192#64) s₀.regs.gpr[29]
  w30 : Word64At s (sp1 + 200#64) s₀.regs.gpr[30]
  w20 : Word64At s (sp1 + 208#64) s₀.regs.gpr[20]
  w19 : Word64At s (sp1 + 216#64) s₀.regs.gpr[19]
  stk : InvAccess E s rPtr aPtr sp1
  memFrame : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q →
    el0ReadByte? s q = el0ReadByte? s₀ q

/-- Live slot memory invariant: every written slot `k < 7` holds `env k` in EL0 memory. -/
def InvSlots (s : State) (aPtr sp1 : BitVec 64) (live : Nat → Prop) (env : Nat → Limbs4) : Prop :=
  ∀ k < 7, live k → FeMemAt s (invSlotPtr aPtr sp1 k) (env k)

private theorem InvFrame.of_reg {E : Env} {rPtr aPtr sp1 : BitVec 64} {s₀ s t : State}
    {w : BitVec 32} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hf : InvFrame E rPtr aPtr sp1 s₀ s) (r : RegPost s t w d v fl)
    (hw : Walks (seeReset s) (seeReset t)) (hd : d < 19) :
    InvFrame E rPtr aPtr sp1 s₀ t where
  x19 := by rw [r.out.2.1, setIfInBounds_ne_inv _ (by omega) (by omega), hf.x19]
  x20 := by rw [r.out.2.1, setIfInBounds_ne_inv _ (by omega) (by omega), hf.x20]
  x29 := by rw [r.out.2.1, setIfInBounds_ne_inv _ (by omega) (by omega), hf.x29]
  sp := r.out.2.2.2.1.trans hf.sp
  callee := fun reg hreg h21 h29 => by
    rw [r.out.2.1, setIfInBounds_ne_inv _ hreg (by omega), hf.callee reg hreg h21 h29]
  w29 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hf.stk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29
  w30 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hf.stk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30
  w20 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hf.stk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20
  w19 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hf.stk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19
  stk := hf.stk.carry hw
  memFrame := fun q hlo hnotR hnotS => by rw [r.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]

private theorem inv_feMemAt_noWrite {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hlow : ptr.toNat + 32 ≤ 2 ^ 55) (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨word64At_frame_of_noWrite hfr (by omega) h.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.2⟩

private theorem InvSlots.of_noWrite {s t : State} {aPtr sp1 : BitVec 64}
    {live : Nat → Prop} {env : Nat → Limbs4}
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55) (hsLow : sp1.toNat + 224 ≤ 2 ^ 55)
    (hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hs : InvSlots s aPtr sp1 live env) : InvSlots t aPtr sp1 live env :=
  fun k hk hl => inv_feMemAt_noWrite hfr (invSlotPtr_low haLow hsLow hk) (hs k hk hl)

/-! ### 3. Callee contract hypotheses for `ct_fe_sqr`, `ct_fe_sqr_n`, and `ct_fe_mul` -/

/-- Callee contract for `bl ct_fe_sqr(dst, src)` writing into stack slot `dst ∈ 1..6`,
stated as a genuine `Region.Contract` from `sqrTarget` to `retPC` (through `ret`). -/
def InvSqrCalleeContract (E : Env) (sqrTarget rPtr aPtr sp1 : BitVec 64) (s₀ : State) : Prop :=
  ∀ (retPC : BitVec 64) (dst src : Nat) (live : Nat → Prop) (env : Nat → Limbs4),
    (∃ rw, E.code retPC rw) → retPC.toNat < 2 ^ 55 →
    1 ≤ dst → dst < 7 → src < 7 → live src →
    Contract E sqrTarget retPC
      (fun u =>
        u.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ u.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧
        u.regs.gpr[30] = retPC ∧ InvFrame E rPtr aPtr sp1 s₀ u ∧ InvSlots u aPtr sp1 live env)
      (fun t =>
        InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (AddChain.stepVal feMul feSqr env (.sq dst src)))

/-- Callee contract for `bl ct_fe_sqr_n(dst, src, k)` writing into stack slot `dst ∈ 1..6`,
stated as a genuine `Region.Contract` from `sqrNTarget` to `retPC` (through `ret`). -/
def InvSqrNCalleeContract (E : Env) (sqrNTarget rPtr aPtr sp1 : BitVec 64) (s₀ : State) : Prop :=
  ∀ (retPC : BitVec 64) (dst src cnt : Nat) (live : Nat → Prop) (env : Nat → Limbs4),
    (∃ rw, E.code retPC rw) → retPC.toNat < 2 ^ 55 →
    1 ≤ dst → dst < 7 → src < 7 → 1 ≤ cnt → cnt < 2 ^ 16 → live src →
    Contract E sqrNTarget retPC
      (fun u =>
        u.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ u.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧
        u.regs.gpr[2] = BitVec.ofNat 64 cnt ∧ u.regs.gpr[30] = retPC ∧
        InvFrame E rPtr aPtr sp1 s₀ u ∧ InvSlots u aPtr sp1 live env)
      (fun t =>
        InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (evalLimbs env (sqN dst src cnt)))

/-- Callee contract for `bl ct_fe_mul(dst, lhs, rhs)` writing into stack slot `dst ∈ 1..6`,
stated as a genuine `Region.Contract` from `mulTarget` to `retPC` (through `ret`). -/
def InvMulSlotCalleeContract (E : Env) (mulTarget rPtr aPtr sp1 : BitVec 64) (s₀ : State) : Prop :=
  ∀ (retPC : BitVec 64) (dst lhs rhs : Nat) (live : Nat → Prop) (env : Nat → Limbs4),
    (∃ rw, E.code retPC rw) → retPC.toNat < 2 ^ 55 →
    1 ≤ dst → dst < 7 → lhs < 7 → rhs < 7 → live lhs → live rhs →
    Contract E mulTarget retPC
      (fun u =>
        u.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ u.regs.gpr[1] = invSlotPtr aPtr sp1 lhs ∧
        u.regs.gpr[2] = invSlotPtr aPtr sp1 rhs ∧ u.regs.gpr[30] = retPC ∧
        InvFrame E rPtr aPtr sp1 s₀ u ∧ InvSlots u aPtr sp1 live env)
      (fun t =>
        InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (AddChain.stepVal feMul feSqr env (.mul dst lhs rhs)))

/-- Callee contract for the final `bl ct_fe_mul(rPtr, t1, aPtr)` writing into `rPtr`,
stated as a genuine `Region.Contract` from `mulTarget` to `retPC` (through `ret`). -/
def InvMulOutCalleeContract (E : Env) (mulTarget retPC rPtr aPtr sp1 : BitVec 64) (s₀ : State) : Prop :=
  ∀ (lhsVal rhsVal : Limbs4),
    Contract E mulTarget retPC
      (fun u =>
        u.regs.gpr[0] = rPtr ∧ u.regs.gpr[1] = invSlotPtr aPtr sp1 4 ∧ u.regs.gpr[2] = aPtr ∧
        u.regs.gpr[30] = retPC ∧ InvFrame E rPtr aPtr sp1 s₀ u ∧
        FeMemAt u (invSlotPtr aPtr sp1 4) lhsVal ∧ FeMemAt u aPtr rhsVal)
      (fun t =>
        InvFrame E rPtr aPtr sp1 s₀ t ∧ FeMemAt t rPtr (feMul lhsVal rhsVal))

/-! ### 4. Reusable single-step combinators for argument setup and calls -/

private theorem inv_step_addSp {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base rPtr aPtr sp1 : BitVec 64} {s₀ : State} {i : Nat} (hi : i < 126)
    (hmem : E.code (pcAt base i) (words i)) {nextW : BitVec 32}
    (hnext : E.code (pcAt base (i + 1)) nextW)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (rd : BitVec 5) (imm : BitVec 12) (hrd : rd.toNat < 19)
    (hcf : classifyForm (words i) = some Forms.AddSubImm.Add.form)
    (henc : Forms.AddSubImm.Add.data.encode ⟨1, rd, 31, imm, 0⟩ = words i)
    {live : Nat → Prop} {env : Nat → Limbs4} {Keep : State → Prop}
    (hKeep : ∀ s t, t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat (sp1 + BitVec.setWidth 64 imm) → Keep s → Keep t) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ Keep s)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧
        t.regs.gpr[rd.toNat]'(by omega) = sp1 + BitVec.setWidth 64 imm ∧ Keep t) := by
  have hcont := inv_cont hi
  have hnr := (inv_facts (Nat.lt_trans hi (by decide : 126 < count))).nr
  refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base i) ?_
  intro s _ cur ⟨hf, hslots, hK⟩
  obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, rd, 31, imm, 0⟩
    (by change rd.toNat < 31; omega) hcf henc
  have hval : (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, 31, imm, 0⟩ (projRegs s)).1 = sp1 + BitVec.setWidth 64 imm := by
    unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
    simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
    change s.regs.SP_EL0 + BitVec.setWidth 64 imm = _; rw [hf.sp]
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat (sp1 + BitVec.setWidth 64 imm) := by
    rw [rt.out.2.1, hval]
  refine ⟨rd.toNat, _, _, t, rt, fun hw => ⟨hf.of_reg rt hw hrd,
    hslots.of_noWrite haLow hf.stk.own.low (fun q _ => rt.frame q),
    by rw [hgpr, Vector.getElem_setIfInBounds, ite_eq_left rfl],
    hKeep s t hgpr hK⟩⟩

private theorem inv_step_subFp {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base rPtr aPtr sp1 : BitVec 64} {s₀ : State} {i : Nat} (hi : i < 126)
    (hmem : E.code (pcAt base i) (words i)) {nextW : BitVec 32}
    (hnext : E.code (pcAt base (i + 1)) nextW)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (rd : BitVec 5) (imm : BitVec 12) (hrd : rd.toNat < 19)
    (hcf : classifyForm (words i) = some Forms.AddSubImm.Sub.form)
    (henc : Forms.AddSubImm.Sub.data.encode ⟨1, rd, 29, imm, 0⟩ = words i)
    {live : Nat → Prop} {env : Nat → Limbs4} {Keep : State → Prop}
    (hKeep : ∀ s t, t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat (sp1 + 192#64 - BitVec.setWidth 64 imm) → Keep s → Keep t) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ Keep s)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧
        t.regs.gpr[rd.toNat]'(by omega) = sp1 + 192#64 - BitVec.setWidth 64 imm ∧ Keep t) := by
  have hcont := inv_cont hi
  have hnr := (inv_facts (Nat.lt_trans hi (by decide : 126 < count))).nr
  refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base i) ?_
  intro s _ cur ⟨hf, hslots, hK⟩
  obtain ⟨t, _, _, rt⟩ := subGpr cur.ready (cur.guard hcont hnr) ⟨1, rd, 29, imm, 0⟩
    (by change rd.toNat < 31; omega) hcf henc
  have hval : (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1, rd, 29, imm, 0⟩ (projRegs s)).1 = sp1 + 192#64 - BitVec.setWidth 64 imm := by
    unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
    simp only [dite_eq_left (by decide : (29 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
    change s.regs.gpr[29] - BitVec.setWidth 64 imm = _; rw [hf.x29]
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat (sp1 + 192#64 - BitVec.setWidth 64 imm) := by
    rw [rt.out.2.1, hval]
  refine ⟨rd.toNat, _, _, t, rt, fun hw => ⟨hf.of_reg rt hw hrd,
    hslots.of_noWrite haLow hf.stk.own.low (fun q _ => rt.frame q),
    by rw [hgpr, Vector.getElem_setIfInBounds, ite_eq_left rfl],
    hKeep s t hgpr hK⟩⟩

private theorem inv_step_orrReg {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base rPtr aPtr sp1 : BitVec 64} {s₀ : State} {i : Nat} (hi : i < 126)
    (hmem : E.code (pcAt base i) (words i)) {nextW : BitVec 32}
    (hnext : E.code (pcAt base (i + 1)) nextW)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (rm rd : BitVec 5) (hrm : rm.toNat < 31) (hrd : rd.toNat < 19)
    (hcf : classifyForm (words i) = some Forms.LogicalShift.Orr.form)
    (henc : Forms.LogicalShift.Orr.data.encode ⟨1, 0, rm, 0, 31, rd⟩ = words i)
    (hbad : Forms.LogicalShift.bad (Forms.LogicalShift.Orr.operands ⟨1, 0, rm, 0, 31, rd⟩) = false)
    {live : Nat → Prop} {env : Nat → Limbs4} {v : BitVec 64} {Keep : State → Prop}
    (hsrc : ∀ s, InvFrame E rPtr aPtr sp1 s₀ s → s.regs.gpr[rm.toNat]'hrm = v)
    (hKeep : ∀ s t, t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat v → Keep s → Keep t) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ Keep s)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧
        t.regs.gpr[rd.toNat]'(by omega) = v ∧ Keep t) := by
  have hcont := inv_cont hi
  have hnr := (inv_facts (Nat.lt_trans hi (by decide : 126 < count))).nr
  refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base i) ?_
  intro s _ cur ⟨hf, hslots, hK⟩
  obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, rm, 0, 31, rd⟩ hcf henc hbad
  have hval : orrValue s ⟨1, 0, rm, 0, 31, rd⟩ = v := by
    unfold orrValue
    change (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) |||
            (IsaWitness.Release.Export.KitL1.rd64G rm (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< 0)) = v
    rw [BitVec.shiftLeft_zero]
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
      ite_eq_right (by omega : rm.toNat ≠ 31),
      Vector.getElem?_eq_getElem hrm, Option.getD_some]
    rw [gprVec_projRegs_bv s rm rm.toNat hrm rfl, hsrc s hf, BitVec.zero_or]
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds rd.toNat v := by
    rw [rt.out.2.1, hval]; rfl
  refine ⟨rd.toNat, _, _, t, rt, fun hw => ⟨hf.of_reg rt hw hrd,
    hslots.of_noWrite haLow hf.stk.own.low (fun q _ => rt.frame q),
    by rw [hgpr, Vector.getElem_setIfInBounds, ite_eq_left rfl],
    hKeep s t hgpr hK⟩⟩

private theorem movz32_val (imm : BitVec 16) (himm : imm ∈ ([2, 3, 5, 11, 22, 23, 44, 88] : List (BitVec 16)))
    (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, imm, 2⟩ g = BitVec.ofNat 64 imm.toNat := by
  change Sail.BitVec.zeroExtend
    (IsaWitness.Forms.Impl.Forms.MoveWide.moveResult .MoveWideOp_Z 0 imm
      (IsaWitness.Release.Export.KitL1.rd32G 2 g)) 64 = BitVec.ofNat 64 imm.toNat
  unfold IsaWitness.Forms.Impl.Forms.MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = true)]
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_N) = true)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at himm
  rcases himm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem inv_step_movz32 {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base rPtr aPtr sp1 : BitVec 64} {s₀ : State} {i : Nat} (hi : i < 126)
    (hmem : E.code (pcAt base i) (words i)) {nextW : BitVec 32}
    (hnext : E.code (pcAt base (i + 1)) nextW)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (imm : BitVec 16) (himm : imm ∈ ([2, 3, 5, 11, 22, 23, 44, 88] : List (BitVec 16)))
    (hcf : classifyForm (words i) = some IsaWitness.Forms.Impl.Forms.MoveWide.Movz.form)
    (henc : IsaWitness.Forms.Impl.Forms.MoveWide.Movz.data.encode ⟨0, 0, imm, 2⟩ = words i)
    (hbad : IsaWitness.Forms.Impl.Forms.MoveWide.bad ⟨0, 0, imm, 2⟩ = false)
    {live : Nat → Prop} {env : Nat → Limbs4} {Keep : State → Prop}
    (hKeep : ∀ s t, t.regs.gpr = s.regs.gpr.setIfInBounds 2 (BitVec.ofNat 64 imm.toNat) → Keep s → Keep t) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ Keep s)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧
        t.regs.gpr[2] = BitVec.ofNat 64 imm.toNat ∧ Keep t) := by
  have hcont := inv_cont hi
  have hnr := (inv_facts (Nat.lt_trans hi (by decide : 126 < count))).nr
  refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base i) ?_
  intro s _ cur ⟨hf, hslots, hK⟩
  obtain ⟨t, _, _, rt⟩ := movz cur.ready (cur.guard hcont hnr) ⟨0, 0, imm, 2⟩ hcf henc hbad
  have hval := movz32_val imm himm (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 2 (BitVec.ofNat 64 imm.toNat) := by
    rw [rt.out.2.1, hval]; rfl
  refine ⟨2, _, _, t, rt, fun hw => ⟨hf.of_reg rt hw (by change (2 : BitVec 5).toNat < 19; decide),
    hslots.of_noWrite haLow hf.stk.own.low (fun q _ => rt.frame q),
    by rw [hgpr, Vector.getElem_setIfInBounds, ite_eq_left (by decide)],
    hKeep s t hgpr hK⟩⟩

private theorem inv_step_bl_sqr {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base sqrTarget rPtr aPtr sp1 : BitVec 64} {s₀ : State}
    {i dst src : Nat} {blW : BitVec 32} {blImm : BitVec 26}
    (hbl : CalleeFrame.BlSite E (pcAt base i) sqrTarget blW blImm)
    (hret : (∃ rw, E.code (pcAt base (i + 1)) rw) ∧ (pcAt base (i + 1)).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hs7 : src < 7)
    {live : Nat → Prop} {env : Nat → Limbs4} (hl : live src)
    (hsqr : InvSqrCalleeContract E sqrTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧
        s.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 src)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (AddChain.stepVal feMul feSqr env (.sq dst src))) := by
  rw [← inv_pcAt_succ base i]
  refine CalleeFrame.compose_bl_call good hdet hbl ?_
    (inv_pcAt_succ base i ▸ hsqr (pcAt base (i + 1)) dst src live env hret.1 hret.2 hd1 hd7 hs7 hl) (fun _ h => h)
  intro s u hpcS ⟨hf, hslots, h0, h1⟩ ru hw _
  have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
  have hsLow := hf.stk.own.low
  refine ⟨
    by rw [ru.gpr, Vector.getElem_set]; exact h0,
    by rw [ru.gpr, Vector.getElem_set]; exact h1,
    by rw [ru.gpr, Vector.getElem_set_self, hpcS],
    ⟨by rw [ru.gpr, Vector.getElem_set]; exact hf.x19,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x20,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x29,
     ru.sp.trans hf.sp,
     fun reg hreg h21 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hf.callee reg hreg h21 h29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
     hf.stk.carry hw,
     fun q hlo hnotR hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]⟩,
    hslots.of_noWrite haLow hsLow hframe⟩

private theorem inv_step_bl_sqrN {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base sqrNTarget rPtr aPtr sp1 : BitVec 64} {s₀ : State}
    {i dst src cnt : Nat} {blW : BitVec 32} {blImm : BitVec 26}
    (hbl : CalleeFrame.BlSite E (pcAt base i) sqrNTarget blW blImm)
    (hret : (∃ rw, E.code (pcAt base (i + 1)) rw) ∧ (pcAt base (i + 1)).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hs7 : src < 7) (hc1 : 1 ≤ cnt) (hc16 : cnt < 2 ^ 16)
    {live : Nat → Prop} {env : Nat → Limbs4} (hl : live src)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧
        s.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧
        s.regs.gpr[2] = BitVec.ofNat 64 cnt)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (evalLimbs env (sqN dst src cnt))) := by
  rw [← inv_pcAt_succ base i]
  refine CalleeFrame.compose_bl_call good hdet hbl ?_
    (inv_pcAt_succ base i ▸ hsqrN (pcAt base (i + 1)) dst src cnt live env hret.1 hret.2 hd1 hd7 hs7 hc1 hc16 hl) (fun _ h => h)
  intro s u hpcS ⟨hf, hslots, h0, h1, h2⟩ ru hw _
  have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
  have hsLow := hf.stk.own.low
  refine ⟨
    by rw [ru.gpr, Vector.getElem_set]; exact h0,
    by rw [ru.gpr, Vector.getElem_set]; exact h1,
    by rw [ru.gpr, Vector.getElem_set]; exact h2,
    by rw [ru.gpr, Vector.getElem_set_self, hpcS],
    ⟨by rw [ru.gpr, Vector.getElem_set]; exact hf.x19,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x20,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x29,
     ru.sp.trans hf.sp,
     fun reg hreg h21 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hf.callee reg hreg h21 h29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
     hf.stk.carry hw,
     fun q hlo hnotR hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]⟩,
    hslots.of_noWrite haLow hsLow hframe⟩

private theorem inv_step_bl_mul {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base mulTarget rPtr aPtr sp1 : BitVec 64} {s₀ : State}
    {i dst lhs rhs : Nat} {blW : BitVec 32} {blImm : BitVec 26}
    (hbl : CalleeFrame.BlSite E (pcAt base i) mulTarget blW blImm)
    (hret : (∃ rw, E.code (pcAt base (i + 1)) rw) ∧ (pcAt base (i + 1)).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hl7 : lhs < 7) (hr7 : rhs < 7)
    {live : Nat → Prop} {env : Nat → Limbs4} (hll : live lhs) (hlr : live rhs)
    (hmul : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧
        s.regs.gpr[0] = invSlotPtr aPtr sp1 dst ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 lhs ∧
        s.regs.gpr[2] = invSlotPtr aPtr sp1 rhs)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (AddChain.stepVal feMul feSqr env (.mul dst lhs rhs))) := by
  rw [← inv_pcAt_succ base i]
  refine CalleeFrame.compose_bl_call good hdet hbl ?_
    (inv_pcAt_succ base i ▸ hmul (pcAt base (i + 1)) dst lhs rhs live env hret.1 hret.2 hd1 hd7 hl7 hr7 hll hlr) (fun _ h => h)
  intro s u hpcS ⟨hf, hslots, h0, h1, h2⟩ ru hw _
  have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
  have hsLow := hf.stk.own.low
  refine ⟨
    by rw [ru.gpr, Vector.getElem_set]; exact h0,
    by rw [ru.gpr, Vector.getElem_set]; exact h1,
    by rw [ru.gpr, Vector.getElem_set]; exact h2,
    by rw [ru.gpr, Vector.getElem_set_self, hpcS],
    ⟨by rw [ru.gpr, Vector.getElem_set]; exact hf.x19,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x20,
     by rw [ru.gpr, Vector.getElem_set]; exact hf.x29,
     ru.sp.trans hf.sp,
     fun reg hreg h21 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hf.callee reg hreg h21 h29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
     word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
     hf.stk.carry hw,
     fun q hlo hnotR hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]⟩,
    hslots.of_noWrite haLow hsLow hframe⟩

/-- Linked BL table for the 30 calls of `ct_fe_inv`:
- indices `7, 14` → `sqrTarget`
- indices `22, 30, 38, 46, 54, 62, 70, 78, 86, 94, 102, 110, 118` → `sqrNTarget`
- indices `11, 18, 26, 34, 42, 50, 58, 66, 74, 82, 90, 98, 106, 114, 122` → `mulTarget` -/
structure InvLinks (E : Env) (base sqrTarget sqrNTarget mulTarget : BitVec 64) : Prop where
  code : ∀ i < count, i ∉ callIndices → E.code (pcAt base i) (words i)
  low : (base + entry).toNat + 4 * count ≤ 2 ^ 55
  sqr : ∀ i ∈ ([7, 14] : List Nat), ∃ w imm, CalleeFrame.BlSite E (pcAt base i) sqrTarget w imm
  sqrN : ∀ i ∈ ([22, 30, 38, 46, 54, 62, 70, 78, 86, 94, 102, 110, 118] : List Nat),
    ∃ w imm, CalleeFrame.BlSite E (pcAt base i) sqrNTarget w imm
  mul : ∀ i ∈ ([11, 18, 26, 34, 42, 50, 58, 66, 74, 82, 90, 98, 106, 114, 122] : List Nat),
    ∃ w imm, CalleeFrame.BlSite E (pcAt base i) mulTarget w imm

private theorem inv_retSite_of_links {E : Env} {base sqrTarget sqrNTarget mulTarget : BitVec 64}
    (hlinks : InvLinks E base sqrTarget sqrNTarget mulTarget) {j : Nat}
    (hj : j < count) (hn : j ∉ callIndices) :
    (∃ rw, E.code (pcAt base j) rw) ∧ (pcAt base j).toNat < 2 ^ 55 :=
  ⟨⟨words j, hlinks.code j hj hn⟩, by
    have hlo := hlinks.low
    unfold pcAt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega⟩

/-- Precondition at entry (`pcAt base 0`) of `ct_fe_inv`. -/
def InvPre (E : Env) (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Prop :=
  s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 + 224#64 ∧
  (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
  InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
  (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)

/-- Postcondition at `ret` (`pcAt base 126`) of `ct_fe_inv`: `rPtr` holds `feInvLimbs a`,
satisfying `(feInvLimbs a).val = a.val ^ (feP - 2) % feP` and `FeCanonical (feInvLimbs a)`. -/
def InvPost (E : Env) (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Prop :=
  s.regs.SP_EL0 = sp1 + 224#64 ∧
  (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
  InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s rPtr (feInvLimbs a) ∧
  (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q →
    el0ReadByte? s q = el0ReadByte? s₀ q)


/-! ### 5. O(1)-size step environments and addition-chain join -/

private def invStepEnvG {α : Type} (fMul : α → α → α) (fSqr : α → α) : Nat → (Nat → α) → (Nat → α)
  | 0, prev => AddChain.stepVal fMul fSqr prev (.sq 1 0)
  | 1, prev => AddChain.stepVal fMul fSqr prev (.mul 1 1 0)
  | 2, prev => AddChain.stepVal fMul fSqr prev (.sq 2 1)
  | 3, prev => AddChain.stepVal fMul fSqr prev (.mul 2 2 0)
  | 4, prev => AddChain.evalVal fMul fSqr prev (sqN 4 2 3)
  | 5, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 2)
  | 6, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 3)
  | 7, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 2)
  | 8, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 2)
  | 9, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 1)
  | 10, prev => AddChain.evalVal fMul fSqr prev (sqN 3 4 11)
  | 11, prev => AddChain.stepVal fMul fSqr prev (.mul 3 3 4)
  | 12, prev => AddChain.evalVal fMul fSqr prev (sqN 5 3 22)
  | 13, prev => AddChain.stepVal fMul fSqr prev (.mul 5 5 3)
  | 14, prev => AddChain.evalVal fMul fSqr prev (sqN 4 5 44)
  | 15, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 5)
  | 16, prev => AddChain.evalVal fMul fSqr prev (sqN 6 4 88)
  | 17, prev => AddChain.stepVal fMul fSqr prev (.mul 4 6 4)
  | 18, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 44)
  | 19, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 5)
  | 20, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 3)
  | 21, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 2)
  | 22, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 23)
  | 23, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 3)
  | 24, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 5)
  | 25, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 0)
  | 26, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 3)
  | 27, prev => AddChain.stepVal fMul fSqr prev (.mul 4 4 1)
  | 28, prev => AddChain.evalVal fMul fSqr prev (sqN 4 4 2)
  | _, prev => prev

private abbrev invStepEnv : Nat → (Nat → Limbs4) → (Nat → Limbs4) :=
  invStepEnvG feMul feSqr

private def invEnv (a : Limbs4) : Nat → Nat → Limbs4
  | 0 => fun r => if r = 0 then a else ⟨1#64, 0#64, 0#64, 0#64⟩
  | n + 1 => invStepEnv n (invEnv a n)

private def invStepDst : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 4 | 6 => 4 | 7 => 4
  | 8 => 4 | 9 => 4 | 10 => 3 | 11 => 3 | 12 => 5 | 13 => 5 | 14 => 4 | 15 => 4
  | 16 => 6 | 17 => 4 | 18 => 4 | 19 => 4 | 20 => 4 | 21 => 4 | 22 => 4 | 23 => 4
  | 24 => 4 | 25 => 4 | 26 => 4 | 27 => 4 | 28 => 4 | _ => 4

private def invLive : Nat → Nat → Prop
  | 0 => fun k => k = 0
  | n + 1 => fun k => k = invStepDst n ∨ invLive n k

private theorem invLive_mono (n : Nat) (k : Nat) (h : invLive n k) : invLive (n + 1) k :=
  Or.inr h

private theorem invLive_le {m n k : Nat} (hle : m ≤ n) (h : invLive m k) : invLive n k := by
  induction hle with
  | refl => exact h
  | step _ ih => exact invLive_mono _ k ih

private theorem invLive_check (n : Nat) (_hn : n ≤ 29) (k : Nat)
    (hk : (if k = 0 then true
           else if k = 1 then decide (1 ≤ n)
           else if k = 2 then decide (3 ≤ n)
           else if k = 4 then decide (5 ≤ n)
           else if k = 3 then decide (11 ≤ n)
           else if k = 5 then decide (13 ≤ n)
           else if k = 6 then decide (17 ≤ n)
           else false) = true) : invLive n k := by
  match k with
  | 0 => exact invLive_le (Nat.zero_le n) rfl
  | 1 => simp only [show ¬(1 = 0) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | 2 => simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | 3 => simp only [show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, show ¬(3 = 4) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | 4 => simp only [show ¬(4 = 0) by decide, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | 5 => simp only [show ¬(5 = 0) by decide, show ¬(5 = 1) by decide, show ¬(5 = 2) by decide, show ¬(5 = 4) by decide, show ¬(5 = 3) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | 6 => simp only [show ¬(6 = 0) by decide, show ¬(6 = 1) by decide, show ¬(6 = 2) by decide, show ¬(6 = 4) by decide, show ¬(6 = 3) by decide, show ¬(6 = 5) by decide, ↓reduceIte, decide_eq_true_eq] at hk; exact invLive_le hk (Or.inl rfl)
  | _ + 7 => simp at hk

private def opDst : AddChain.Op → Nat
  | .mov d _ => d
  | .sq d _ => d
  | .mul d _ _ => d

private theorem evalVal_preserves_slot0 {α : Type} {fMul : α → α → α} {fSqr : α → α}
    (ops : List AddChain.Op) (h : ops.all (fun op => opDst op != 0) = true) :
    ∀ (env : Nat → α), AddChain.evalVal fMul fSqr env ops 0 = env 0 := by
  induction ops with
  | nil => intro env; rfl
  | cons op rest ih =>
    intro env
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    dsimp only [AddChain.evalVal]
    rw [ih h.2]
    cases op with
    | mov d s => simp only [AddChain.stepVal, show ¬(0 = d) from Ne.symm h.1, ↓reduceIte]
    | sq d s => simp only [AddChain.stepVal, show ¬(0 = d) from Ne.symm h.1, ↓reduceIte]
    | mul d l r => simp only [AddChain.stepVal, show ¬(0 = d) from Ne.symm h.1, ↓reduceIte]

private def feInvChain29 : List AddChain.Op :=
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
  sqN 4 4 2

private theorem feInvChain29_no0 : feInvChain29.all (fun op => opDst op != 0) = true := by
  decide +kernel

private theorem evalLimbs_feInvChain29 (a : Limbs4) :
    evalLimbs (invEnv a 0) feInvChain29 = invEnv a 29 := by
  unfold feInvChain29
  repeat rw [evalLimbs_append]
  have h1 : evalLimbs (invEnv a 0) (sqN 1 0 1) = invEnv a 1 := rfl
  have h2 : evalLimbs (invEnv a 1) [.mul 1 1 0] = invEnv a 2 := rfl
  have h3 : evalLimbs (invEnv a 2) (sqN 2 1 1) = invEnv a 3 := rfl
  have h4 : evalLimbs (invEnv a 3) [.mul 2 2 0] = invEnv a 4 := rfl
  have h5 : evalLimbs (invEnv a 4) (sqN 4 2 3) = invEnv a 5 := rfl
  have h6 : evalLimbs (invEnv a 5) [.mul 4 4 2] = invEnv a 6 := rfl
  have h7 : evalLimbs (invEnv a 6) (sqN 4 4 3) = invEnv a 7 := rfl
  have h8 : evalLimbs (invEnv a 7) [.mul 4 4 2] = invEnv a 8 := rfl
  have h9 : evalLimbs (invEnv a 8) (sqN 4 4 2) = invEnv a 9 := rfl
  have h10 : evalLimbs (invEnv a 9) [.mul 4 4 1] = invEnv a 10 := rfl
  have h11 : evalLimbs (invEnv a 10) (sqN 3 4 11) = invEnv a 11 := rfl
  have h12 : evalLimbs (invEnv a 11) [.mul 3 3 4] = invEnv a 12 := rfl
  have h13 : evalLimbs (invEnv a 12) (sqN 5 3 22) = invEnv a 13 := rfl
  have h14 : evalLimbs (invEnv a 13) [.mul 5 5 3] = invEnv a 14 := rfl
  have h15 : evalLimbs (invEnv a 14) (sqN 4 5 44) = invEnv a 15 := rfl
  have h16 : evalLimbs (invEnv a 15) [.mul 4 4 5] = invEnv a 16 := rfl
  have h17 : evalLimbs (invEnv a 16) (sqN 6 4 88) = invEnv a 17 := rfl
  have h18 : evalLimbs (invEnv a 17) [.mul 4 6 4] = invEnv a 18 := rfl
  have h19 : evalLimbs (invEnv a 18) (sqN 4 4 44) = invEnv a 19 := rfl
  have h20 : evalLimbs (invEnv a 19) [.mul 4 4 5] = invEnv a 20 := rfl
  have h21 : evalLimbs (invEnv a 20) (sqN 4 4 3) = invEnv a 21 := rfl
  have h22 : evalLimbs (invEnv a 21) [.mul 4 4 2] = invEnv a 22 := rfl
  have h23 : evalLimbs (invEnv a 22) (sqN 4 4 23) = invEnv a 23 := rfl
  have h24 : evalLimbs (invEnv a 23) [.mul 4 4 3] = invEnv a 24 := rfl
  have h25 : evalLimbs (invEnv a 24) (sqN 4 4 5) = invEnv a 25 := rfl
  have h26 : evalLimbs (invEnv a 25) [.mul 4 4 0] = invEnv a 26 := rfl
  have h27 : evalLimbs (invEnv a 26) (sqN 4 4 3) = invEnv a 27 := rfl
  have h28 : evalLimbs (invEnv a 27) [.mul 4 4 1] = invEnv a 28 := rfl
  have h29 : evalLimbs (invEnv a 28) (sqN 4 4 2) = invEnv a 29 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]

private theorem invEnv_slot0_29 (a : Limbs4) : invEnv a 29 0 = a := by
  rw [← evalLimbs_feInvChain29 a]
  exact evalVal_preserves_slot0 feInvChain29 feInvChain29_no0 (invEnv a 0)

private theorem feInvLimbs_eq_mul29 (a : Limbs4) :
    feMul (invEnv a 29 4) a = feInvLimbs a := by
  unfold feInvLimbs
  have hch : feInvChain = feInvChain29 ++ [.mul 4 4 0] := rfl
  have h0 : (fun r => if r = 0 then a else (⟨1#64, 0#64, 0#64, 0#64⟩ : Limbs4)) = invEnv a 0 := rfl
  rw [hch, h0, evalLimbs_append, evalLimbs_feInvChain29]
  change feMul (invEnv a 29 4) a = feMul (invEnv a 29 4) (invEnv a 29 0)
  rw [invEnv_slot0_29 a]

theorem feInvLimbs_canonical (a : Limbs4) : FeCanonical (feInvLimbs a) := by
  rw [← feInvLimbs_eq_mul29 a]
  exact feMul_canonical _ _

theorem feInvLimbs_val (a : Limbs4) : (feInvLimbs a).val = a.val ^ (feP - 2) % feP := by
  have hcan : (feInvLimbs a).val < feP := feInvLimbs_canonical a
  rw [← Nat.mod_eq_of_lt hcan]
  unfold feInvLimbs
  rw [evalLimbs_val_mod]
  have hinit : (fun k => ((if k = 0 then a else ⟨1#64, 0#64, 0#64, 0#64⟩ : Limbs4)).val % feP) =
      (fun r => if r = 0 then a.val % feP else 1 % feP) := by
    funext k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have h1 : (Limbs4.mk 1#64 0#64 0#64 0#64).val = 1 := by decide
      rw [h1]
  rw [hinit]
  exact feInvChain_mod a.val

private theorem inv_sp_eq_slot (aPtr sp1 : BitVec 64) :
    sp1 + BitVec.setWidth 64 (96 : BitVec 12) = invSlotPtr aPtr sp1 3 ∧
    sp1 + BitVec.setWidth 64 (64 : BitVec 12) = invSlotPtr aPtr sp1 4 ∧
    sp1 + BitVec.setWidth 64 (32 : BitVec 12) = invSlotPtr aPtr sp1 5 ∧
    sp1 + BitVec.setWidth 64 (0 : BitVec 12) = invSlotPtr aPtr sp1 6 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold invSlotPtr; bv_omega

private theorem inv_fp_eq_slot (aPtr sp1 : BitVec 64) :
    sp1 + 192#64 - BitVec.setWidth 64 (32 : BitVec 12) = invSlotPtr aPtr sp1 1 ∧
    sp1 + 192#64 - BitVec.setWidth 64 (64 : BitVec 12) = invSlotPtr aPtr sp1 2 := by
  constructor <;> (unfold invSlotPtr; bv_omega)

/-- Generic 4-instruction `sqr_n` call block (`i..i+4`): sets `x0=dst, x1=src, x2=cnt` and calls `ct_fe_sqr_n`. -/
private theorem inv_block_sqrN {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base sqrNTarget rPtr aPtr sp1 : BitVec 64} {s₀ : State}
    {i dst src cnt : Nat} {blW : BitVec 32} {blImm : BitVec 26}
    (hbl : CalleeFrame.BlSite E (pcAt base (i + 3)) sqrNTarget blW blImm)
    (hret : (∃ rw, E.code (pcAt base (i + 4)) rw) ∧ (pcAt base (i + 4)).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hs7 : src < 7) (hc1 : 1 ≤ cnt) (hc16 : cnt < 2 ^ 16)
    {live : Nat → Prop} {env : Nat → Limbs4} (hl : live src)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀)
    (hs0 : Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst))
    (hs1 : Contract E (pcAt base (i + 1)) (pcAt base (i + 2))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ s.regs.gpr[0] = invSlotPtr aPtr sp1 dst)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst))
    (hs2 : Contract E (pcAt base (i + 2)) (pcAt base (i + 3))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧ s.regs.gpr[0] = invSlotPtr aPtr sp1 dst)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[2] = BitVec.ofNat 64 cnt ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 src ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst)) :
    Contract E (pcAt base i) (pcAt base (i + 4))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (evalLimbs env (sqN dst src cnt))) := by
  have hbl' := inv_step_bl_sqrN good hdet hbl hret haLow hd1 hd7 hs7 hc1 hc16 (live := live) (env := env) hl hsqrN
  exact Contract.seq hs0 (Contract.seq hs1 (Contract.seq hs2
    (Contract.conseq (fun _ ⟨hf, hsl, h2, h1, h0⟩ => ⟨hf, hsl, h0, h1, h2⟩) hbl' (fun _ h => h))))

/-- Generic 4-instruction `mul` call block (`i..i+4`): sets `x0=dst, x1=lhs, x2=rhs` and calls `ct_fe_mul`. -/
private theorem inv_block_mul {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {base mulTarget rPtr aPtr sp1 : BitVec 64} {s₀ : State}
    {i dst lhs rhs : Nat} {blW : BitVec 32} {blImm : BitVec 26}
    (hbl : CalleeFrame.BlSite E (pcAt base (i + 3)) mulTarget blW blImm)
    (hret : (∃ rw, E.code (pcAt base (i + 4)) rw) ∧ (pcAt base (i + 4)).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hl7 : lhs < 7) (hr7 : rhs < 7)
    {live : Nat → Prop} {env : Nat → Limbs4} (hll : live lhs) (hlr : live rhs)
    (hmul : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀)
    (hs0 : Contract E (pcAt base i) (pcAt base (i + 1))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst))
    (hs1 : Contract E (pcAt base (i + 1)) (pcAt base (i + 2))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ s.regs.gpr[0] = invSlotPtr aPtr sp1 dst)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 lhs ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst))
    (hs2 : Contract E (pcAt base (i + 2)) (pcAt base (i + 3))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 lhs ∧ s.regs.gpr[0] = invSlotPtr aPtr sp1 dst)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 live env ∧ t.regs.gpr[2] = invSlotPtr aPtr sp1 rhs ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 lhs ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 dst)) :
    Contract E (pcAt base i) (pcAt base (i + 4))
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 live env)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (AddChain.stepVal feMul feSqr env (.mul dst lhs rhs))) := by
  have hbl' := inv_step_bl_mul good hdet hbl hret haLow hd1 hd7 hl7 hr7 (live := live) (env := env) hll hlr hmul
  exact Contract.seq hs0 (Contract.seq hs1 (Contract.seq hs2
    (Contract.conseq (fun _ ⟨hf, hsl, h2, h1, h0⟩ => ⟨hf, hsl, h0, h1, h2⟩) hbl' (fun _ h => h))))

private theorem inv_chain_2_10
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget sqrNTarget mulTarget : BitVec 64)
    (hlinks : InvLinks E base sqrTarget sqrNTarget mulTarget)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hsqr : InvSqrCalleeContract E sqrTarget rPtr aPtr sp1 s₀)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀)
    (hmulSlot : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base 8) (pcAt base 43)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 1) (invEnv a 1))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 10) (invEnv a 10)) := by
  have hspEq := inv_sp_eq_slot aPtr sp1
  have hfpEq := inv_fp_eq_slot aPtr sp1
  have hc2 : Contract E (pcAt base 8) (pcAt base 12)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 1) (invEnv a 1))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 2) (invEnv a 2)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 11 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 1) (lhs := 1) (rhs := 0)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 1 (by decide) 1 (by decide)) (invLive_check 1 (by decide) 0 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_subFp good hdet (i := 8) (by decide) (hlinks.code 8 (by decide) (by decide)) (hlinks.code 9 (by decide) (by decide)) haLow 0 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hfpEq.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 9) (by decide) (hlinks.code 9 (by decide) (by decide)) (hlinks.code 10 (by decide) (by decide)) haLow 1 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_orrReg good hdet (i := 10) (by decide) (hlinks.code 10 (by decide) (by decide)) hbl.mem haLow 19 2 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ hf => hf.x19) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, h, hk⟩))
  have hc3 : Contract E (pcAt base 12) (pcAt base 15)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 2) (invEnv a 2))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 3) (invEnv a 3)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqr 14 (by decide)
    have hs0 : Contract E (pcAt base 12) (pcAt base 13)
        (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 2) (invEnv a 2))
        (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 2) (invEnv a 2) ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 2) :=
      Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩)
        (inv_step_subFp good hdet (live := invLive 2) (env := invEnv a 2) (i := 12) (by decide)
          (hlinks.code 12 (by decide) (by decide)) (hlinks.code 13 (by decide) (by decide))
          haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := fun _ => True) (fun _ _ _ _ => trivial))
        (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hfpEq.2 ▸ h⟩)
    have hs1 : Contract E (pcAt base 13) (pcAt base 14)
        (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 2) (invEnv a 2) ∧ s.regs.gpr[0] = invSlotPtr aPtr sp1 2)
        (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 2) (invEnv a 2) ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 1 ∧ t.regs.gpr[0] = invSlotPtr aPtr sp1 2) :=
      Contract.conseq (fun _ h => h)
        (inv_step_subFp good hdet (live := invLive 2) (env := invEnv a 2) (i := 13) (by decide)
          (hlinks.code 13 (by decide) (by decide)) hbl.mem
          haLow 1 32 (by decide) (by decide +kernel) (by decide +kernel)
          (Keep := fun s => s.regs.gpr[0] = invSlotPtr aPtr sp1 2)
          (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]))
        (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.1 ▸ h, hk⟩)
    have hbl' := inv_step_bl_sqr good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 2) (src := 1)
      (by decide) (by decide) (by decide) (live := invLive 2) (env := invEnv a 2) (invLive_check 2 (by decide) 1 (by decide)) hsqr
    exact Contract.seq hs0 (Contract.seq hs1
      (Contract.conseq (fun _ ⟨hf, hsl, h1, h0⟩ => ⟨hf, hsl, h0, h1⟩) hbl' (fun _ h => h)))
  have hc4 : Contract E (pcAt base 15) (pcAt base 19)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 3) (invEnv a 3))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 4) (invEnv a 4)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 18 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 2) (lhs := 2) (rhs := 0)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 3 (by decide) 2 (by decide)) (invLive_check 3 (by decide) 0 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_subFp good hdet (i := 15) (by decide) (hlinks.code 15 (by decide) (by decide)) (hlinks.code 16 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hfpEq.2 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 16) (by decide) (hlinks.code 16 (by decide) (by decide)) (hlinks.code 17 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.2 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_orrReg good hdet (i := 17) (by decide) (hlinks.code 17 (by decide) (by decide)) hbl.mem haLow 19 2 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ hf => hf.x19) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, h, hk⟩))
  have hc5 : Contract E (pcAt base 19) (pcAt base 23)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 4) (invEnv a 4))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 5) (invEnv a 5)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 22 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 2) (cnt := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 4 (by decide) 2 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 19) (by decide) (hlinks.code 19 (by decide) (by decide)) (hlinks.code 20 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 20) (by decide) (hlinks.code 20 (by decide) (by decide)) (hlinks.code 21 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.2 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 21) (by decide) (hlinks.code 21 (by decide) (by decide)) hbl.mem haLow 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc6 : Contract E (pcAt base 23) (pcAt base 27)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 5) (invEnv a 5))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 6) (invEnv a 6)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 26 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 2)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 5 (by decide) 4 (by decide)) (invLive_check 5 (by decide) 2 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 23) (by decide) (hlinks.code 23 (by decide) (by decide)) (hlinks.code 24 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 24) (by decide) (hlinks.code 24 (by decide) (by decide)) (hlinks.code 25 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 25) (by decide) (hlinks.code 25 (by decide) (by decide)) hbl.mem haLow 2 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.2 ▸ h, hk⟩))
  have hc7 : Contract E (pcAt base 27) (pcAt base 31)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 6) (invEnv a 6))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 7) (invEnv a 7)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 30 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 6 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 27) (by decide) (hlinks.code 27 (by decide) (by decide)) (hlinks.code 28 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 28) (by decide) (hlinks.code 28 (by decide) (by decide)) (hlinks.code 29 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 29) (by decide) (hlinks.code 29 (by decide) (by decide)) hbl.mem haLow 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc8 : Contract E (pcAt base 31) (pcAt base 35)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 7) (invEnv a 7))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 8) (invEnv a 8)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 34 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 2)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 7 (by decide) 4 (by decide)) (invLive_check 7 (by decide) 2 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 31) (by decide) (hlinks.code 31 (by decide) (by decide)) (hlinks.code 32 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 32) (by decide) (hlinks.code 32 (by decide) (by decide)) (hlinks.code 33 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 33) (by decide) (hlinks.code 33 (by decide) (by decide)) hbl.mem haLow 2 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.2 ▸ h, hk⟩))
  have hc9 : Contract E (pcAt base 35) (pcAt base 39)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 8) (invEnv a 8))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 9) (invEnv a 9)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 38 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 8 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 35) (by decide) (hlinks.code 35 (by decide) (by decide)) (hlinks.code 36 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 36) (by decide) (hlinks.code 36 (by decide) (by decide)) (hlinks.code 37 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 37) (by decide) (hlinks.code 37 (by decide) (by decide)) hbl.mem haLow 2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc10 : Contract E (pcAt base 39) (pcAt base 43)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 9) (invEnv a 9))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 10) (invEnv a 10)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 42 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 1)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 9 (by decide) 4 (by decide)) (invLive_check 9 (by decide) 1 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 39) (by decide) (hlinks.code 39 (by decide) (by decide)) (hlinks.code 40 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 40) (by decide) (hlinks.code 40 (by decide) (by decide)) (hlinks.code 41 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 41) (by decide) (hlinks.code 41 (by decide) (by decide)) hbl.mem haLow 2 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.1 ▸ h, hk⟩))
  exact Contract.seq hc2 (Contract.seq hc3 (Contract.seq hc4 (Contract.seq hc5 (Contract.seq hc6 (Contract.seq hc7 (Contract.seq hc8 (Contract.seq hc9 (hc10))))))))

private theorem inv_chain_11_20
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget sqrNTarget mulTarget : BitVec 64)
    (hlinks : InvLinks E base sqrTarget sqrNTarget mulTarget)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (_hsqr : InvSqrCalleeContract E sqrTarget rPtr aPtr sp1 s₀)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀)
    (hmulSlot : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base 43) (pcAt base 83)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 10) (invEnv a 10))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 20) (invEnv a 20)) := by
  have hspEq := inv_sp_eq_slot aPtr sp1
  have hfpEq := inv_fp_eq_slot aPtr sp1
  have hc11 : Contract E (pcAt base 43) (pcAt base 47)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 10) (invEnv a 10))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 11) (invEnv a 11)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 46 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 3) (src := 4) (cnt := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 10 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 43) (by decide) (hlinks.code 43 (by decide) (by decide)) (hlinks.code 44 (by decide) (by decide)) haLow 0 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 44) (by decide) (hlinks.code 44 (by decide) (by decide)) (hlinks.code 45 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 45) (by decide) (hlinks.code 45 (by decide) (by decide)) hbl.mem haLow 11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc12 : Contract E (pcAt base 47) (pcAt base 51)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 11) (invEnv a 11))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 12) (invEnv a 12)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 50 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 3) (lhs := 3) (rhs := 4)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 11 (by decide) 3 (by decide)) (invLive_check 11 (by decide) 4 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 47) (by decide) (hlinks.code 47 (by decide) (by decide)) (hlinks.code 48 (by decide) (by decide)) haLow 0 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 48) (by decide) (hlinks.code 48 (by decide) (by decide)) (hlinks.code 49 (by decide) (by decide)) haLow 1 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 49) (by decide) (hlinks.code 49 (by decide) (by decide)) hbl.mem haLow 2 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩))
  have hc13 : Contract E (pcAt base 51) (pcAt base 55)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 12) (invEnv a 12))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 13) (invEnv a 13)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 54 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 5) (src := 3) (cnt := 22)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 12 (by decide) 3 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 51) (by decide) (hlinks.code 51 (by decide) (by decide)) (hlinks.code 52 (by decide) (by decide)) haLow 0 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 52) (by decide) (hlinks.code 52 (by decide) (by decide)) (hlinks.code 53 (by decide) (by decide)) haLow 1 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 53) (by decide) (hlinks.code 53 (by decide) (by decide)) hbl.mem haLow 22 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc14 : Contract E (pcAt base 55) (pcAt base 59)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 13) (invEnv a 13))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 14) (invEnv a 14)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 58 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 5) (lhs := 5) (rhs := 3)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 13 (by decide) 5 (by decide)) (invLive_check 13 (by decide) 3 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 55) (by decide) (hlinks.code 55 (by decide) (by decide)) (hlinks.code 56 (by decide) (by decide)) haLow 0 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 56) (by decide) (hlinks.code 56 (by decide) (by decide)) (hlinks.code 57 (by decide) (by decide)) haLow 1 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 57) (by decide) (hlinks.code 57 (by decide) (by decide)) hbl.mem haLow 2 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.1 ▸ h, hk⟩))
  have hc15 : Contract E (pcAt base 59) (pcAt base 63)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 14) (invEnv a 14))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 15) (invEnv a 15)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 62 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 5) (cnt := 44)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 14 (by decide) 5 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 59) (by decide) (hlinks.code 59 (by decide) (by decide)) (hlinks.code 60 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 60) (by decide) (hlinks.code 60 (by decide) (by decide)) (hlinks.code 61 (by decide) (by decide)) haLow 1 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 61) (by decide) (hlinks.code 61 (by decide) (by decide)) hbl.mem haLow 44 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc16 : Contract E (pcAt base 63) (pcAt base 67)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 15) (invEnv a 15))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 16) (invEnv a 16)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 66 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 5)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 15 (by decide) 4 (by decide)) (invLive_check 15 (by decide) 5 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 63) (by decide) (hlinks.code 63 (by decide) (by decide)) (hlinks.code 64 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 64) (by decide) (hlinks.code 64 (by decide) (by decide)) (hlinks.code 65 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 65) (by decide) (hlinks.code 65 (by decide) (by decide)) hbl.mem haLow 2 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h, hk⟩))
  have hc17 : Contract E (pcAt base 67) (pcAt base 71)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 16) (invEnv a 16))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 17) (invEnv a 17)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 70 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 6) (src := 4) (cnt := 88)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 16 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 67) (by decide) (hlinks.code 67 (by decide) (by decide)) (hlinks.code 68 (by decide) (by decide)) haLow 0 0 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.2.2 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 68) (by decide) (hlinks.code 68 (by decide) (by decide)) (hlinks.code 69 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 69) (by decide) (hlinks.code 69 (by decide) (by decide)) hbl.mem haLow 88 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc18 : Contract E (pcAt base 71) (pcAt base 75)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 17) (invEnv a 17))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 18) (invEnv a 18)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 74 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 6) (rhs := 4)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 17 (by decide) 6 (by decide)) (invLive_check 17 (by decide) 4 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 71) (by decide) (hlinks.code 71 (by decide) (by decide)) (hlinks.code 72 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 72) (by decide) (hlinks.code 72 (by decide) (by decide)) (hlinks.code 73 (by decide) (by decide)) haLow 1 0 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.2.2 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 73) (by decide) (hlinks.code 73 (by decide) (by decide)) hbl.mem haLow 2 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩))
  have hc19 : Contract E (pcAt base 75) (pcAt base 79)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 18) (invEnv a 18))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 19) (invEnv a 19)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 78 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 44)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 18 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 75) (by decide) (hlinks.code 75 (by decide) (by decide)) (hlinks.code 76 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 76) (by decide) (hlinks.code 76 (by decide) (by decide)) (hlinks.code 77 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 77) (by decide) (hlinks.code 77 (by decide) (by decide)) hbl.mem haLow 44 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc20 : Contract E (pcAt base 79) (pcAt base 83)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 19) (invEnv a 19))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 20) (invEnv a 20)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 82 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 5)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 19 (by decide) 4 (by decide)) (invLive_check 19 (by decide) 5 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 79) (by decide) (hlinks.code 79 (by decide) (by decide)) (hlinks.code 80 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 80) (by decide) (hlinks.code 80 (by decide) (by decide)) (hlinks.code 81 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 81) (by decide) (hlinks.code 81 (by decide) (by decide)) hbl.mem haLow 2 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.2.1 ▸ h, hk⟩))
  exact Contract.seq hc11 (Contract.seq hc12 (Contract.seq hc13 (Contract.seq hc14 (Contract.seq hc15 (Contract.seq hc16 (Contract.seq hc17 (Contract.seq hc18 (Contract.seq hc19 (hc20)))))))))

private theorem inv_chain_21_29
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget sqrNTarget mulTarget : BitVec 64)
    (hlinks : InvLinks E base sqrTarget sqrNTarget mulTarget)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (_hsqr : InvSqrCalleeContract E sqrTarget rPtr aPtr sp1 s₀)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀)
    (hmulSlot : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀) :
    Contract E (pcAt base 83) (pcAt base 119)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 20) (invEnv a 20))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 29) (invEnv a 29)) := by
  have hspEq := inv_sp_eq_slot aPtr sp1
  have hfpEq := inv_fp_eq_slot aPtr sp1
  have hc21 : Contract E (pcAt base 83) (pcAt base 87)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 20) (invEnv a 20))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 21) (invEnv a 21)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 86 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 20 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 83) (by decide) (hlinks.code 83 (by decide) (by decide)) (hlinks.code 84 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 84) (by decide) (hlinks.code 84 (by decide) (by decide)) (hlinks.code 85 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 85) (by decide) (hlinks.code 85 (by decide) (by decide)) hbl.mem haLow 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc22 : Contract E (pcAt base 87) (pcAt base 91)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 21) (invEnv a 21))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 22) (invEnv a 22)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 90 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 2)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 21 (by decide) 4 (by decide)) (invLive_check 21 (by decide) 2 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 87) (by decide) (hlinks.code 87 (by decide) (by decide)) (hlinks.code 88 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 88) (by decide) (hlinks.code 88 (by decide) (by decide)) (hlinks.code 89 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 89) (by decide) (hlinks.code 89 (by decide) (by decide)) hbl.mem haLow 2 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.2 ▸ h, hk⟩))
  have hc23 : Contract E (pcAt base 91) (pcAt base 95)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 22) (invEnv a 22))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 23) (invEnv a 23)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 94 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 23)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 22 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 91) (by decide) (hlinks.code 91 (by decide) (by decide)) (hlinks.code 92 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 92) (by decide) (hlinks.code 92 (by decide) (by decide)) (hlinks.code 93 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 93) (by decide) (hlinks.code 93 (by decide) (by decide)) hbl.mem haLow 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc24 : Contract E (pcAt base 95) (pcAt base 99)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 23) (invEnv a 23))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 24) (invEnv a 24)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 98 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 3)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 23 (by decide) 4 (by decide)) (invLive_check 23 (by decide) 3 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 95) (by decide) (hlinks.code 95 (by decide) (by decide)) (hlinks.code 96 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 96) (by decide) (hlinks.code 96 (by decide) (by decide)) (hlinks.code 97 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 97) (by decide) (hlinks.code 97 (by decide) (by decide)) hbl.mem haLow 2 96 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.1 ▸ h, hk⟩))
  have hc25 : Contract E (pcAt base 99) (pcAt base 103)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 24) (invEnv a 24))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 25) (invEnv a 25)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 102 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 24 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 99) (by decide) (hlinks.code 99 (by decide) (by decide)) (hlinks.code 100 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 100) (by decide) (hlinks.code 100 (by decide) (by decide)) (hlinks.code 101 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 101) (by decide) (hlinks.code 101 (by decide) (by decide)) hbl.mem haLow 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc26 : Contract E (pcAt base 103) (pcAt base 107)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 25) (invEnv a 25))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 26) (invEnv a 26)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 106 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 0)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 25 (by decide) 4 (by decide)) (invLive_check 25 (by decide) 0 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 103) (by decide) (hlinks.code 103 (by decide) (by decide)) (hlinks.code 104 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 104) (by decide) (hlinks.code 104 (by decide) (by decide)) (hlinks.code 105 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_orrReg good hdet (i := 105) (by decide) (hlinks.code 105 (by decide) (by decide)) hbl.mem haLow 19 2 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ hf => hf.x19) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, h, hk⟩))
  have hc27 : Contract E (pcAt base 107) (pcAt base 111)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 26) (invEnv a 26))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 27) (invEnv a 27)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 110 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 26 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 107) (by decide) (hlinks.code 107 (by decide) (by decide)) (hlinks.code 108 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 108) (by decide) (hlinks.code 108 (by decide) (by decide)) (hlinks.code 109 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 109) (by decide) (hlinks.code 109 (by decide) (by decide)) hbl.mem haLow 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  have hc28 : Contract E (pcAt base 111) (pcAt base 115)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 27) (invEnv a 27))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 28) (invEnv a 28)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 114 (by decide)
    exact inv_block_mul good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (lhs := 4) (rhs := 1)
      (by decide) (by decide) (by decide) (by decide)
      (invLive_check 27 (by decide) 4 (by decide)) (invLive_check 27 (by decide) 1 (by decide)) hmulSlot
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 111) (by decide) (hlinks.code 111 (by decide) (by decide)) (hlinks.code 112 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 112) (by decide) (hlinks.code 112 (by decide) (by decide)) (hlinks.code 113 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) (Contract.conseq (fun _ h => h) (inv_step_subFp good hdet (i := 113) (by decide) (hlinks.code 113 (by decide) (by decide)) hbl.mem haLow 2 32 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hfpEq.1 ▸ h, hk⟩))
  have hc29 : Contract E (pcAt base 115) (pcAt base 119)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 28) (invEnv a 28))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 29) (invEnv a 29)) := by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.sqrN 118 (by decide)
    exact inv_block_sqrN good hdet hbl (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 4) (src := 4) (cnt := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (invLive_check 28 (by decide) 4 (by decide)) hsqrN
      (Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩) (inv_step_addSp good hdet (i := 115) (by decide) (hlinks.code 115 (by decide) (by decide)) (hlinks.code 116 (by decide) (by decide)) haLow 0 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun _ => True)) (fun _ _ _ _ => trivial)) (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)) (Contract.conseq (fun _ h => h) (inv_step_addSp good hdet (i := 116) (by decide) (hlinks.code 116 (by decide) (by decide)) (hlinks.code 117 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[0] = _)) (fun _ _ hg h0 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0])) (fun _ ⟨hf, hsl, h, hk⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h, hk⟩)) ((inv_step_movz32 good hdet (i := 117) (by decide) (hlinks.code 117 (by decide) (by decide)) hbl.mem haLow 2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Keep := (fun s => s.regs.gpr[1] = _ ∧ s.regs.gpr[0] = _)) (fun _ _ hg ⟨h1, h0⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1], by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0]⟩)))
  exact Contract.seq hc21 (Contract.seq hc22 (Contract.seq hc23 (Contract.seq hc24 (Contract.seq hc25 (Contract.seq hc26 (Contract.seq hc27 (Contract.seq hc28 (hc29))))))))

/-- Full binary-to-math `Region.Contract` for `ct_fe_inv` (entry `pcAt base 0` to `ret` at `pcAt base 126`).
Proves `FeMemAt t rPtr (feInvLimbs a)`, where `(feInvLimbs a).val = a.val ^ (feP - 2) % feP` and `FeCanonical (feInvLimbs a)`. -/
theorem ct_fe_inv_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget sqrNTarget mulTarget : BitVec 64)
    (hlinks : InvLinks E base sqrTarget sqrNTarget mulTarget)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55) (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 144#64) 368 (aPtr + BitVec.ofNat 64 j))
    (hsqr : InvSqrCalleeContract E sqrTarget rPtr aPtr sp1 s₀)
    (hsqrN : InvSqrNCalleeContract E sqrNTarget rPtr aPtr sp1 s₀)
    (hmulSlot : InvMulSlotCalleeContract E mulTarget rPtr aPtr sp1 s₀)
    (hmulOut : InvMulOutCalleeContract E mulTarget (pcAt base 123) rPtr aPtr sp1 s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (InvPre E rPtr aPtr sp1 a s₀)
      (InvPost E rPtr aPtr sp1 a s₀) := by
  have hspEq := inv_sp_eq_slot aPtr sp1
  have hfpEq := inv_fp_eq_slot aPtr sp1
  -- Prologue + Call 1 (0..8): set up 224B frame, save x29/x30/x20/x19, call ct_fe_sqr(x2, a)
  have hPro : Contract E (pcAt base 0) (pcAt base 8)
      (InvPre E rPtr aPtr sp1 a s₀)
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧
        InvSlots t aPtr sp1 (invLive 1) (invEnv a 1)) := by
    -- 0: sub sp, sp, #224
    have h0 : Contract E (pcAt base 0) (pcAt base 1) (InvPre E rPtr aPtr sp1 a s₀)
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 0 (by decide) (by decide)
      have hnext := hlinks.code 1 (by decide) (by decide)
      have hcont := inv_cont (i := 0) (by decide)
      have hnr := (inv_facts (i := 0) (by decide)).nr
      refine step_sp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 0) ?_
      intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := subSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 224, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hsp' : t.regs.SP_EL0 = sp1 := by
        rw [rt.sp]; unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
        simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
        change s.regs.SP_EL0 - 224#64 = sp1; rw [hsp]; bv_omega
      refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], hsp',
        fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
        hstk.carry hw, inv_feMemAt_noWrite (fun q _ => rt.frame q) haLow ha,
        fun q hlo _ _ => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
    -- 1: stp x29, x30, [sp, #192]
    have h1 : Contract E (pcAt base 1) (pcAt base 2)
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 1 (by decide) (by decide)
      have hnext := hlinks.code 2 (by decide) (by decide)
      have hcont := inv_cont (i := 1) (by decide)
      have hnr := (inv_facts (i := 1) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 1) ⟨1, 24, 30, 31, 29⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, ha, hmem0⟩
      have hva : pairVa ⟨1, 24, 30, 31, 29⟩ s = sp1 + 192#64 := by change s.regs.SP_EL0 + 192#64 = _; rw [hsp]
      have hd0 : storeData 64 (⟨1, 24, 30, 31, 29⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[29] := by
        change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
      have hd1 : storeData 64 (⟨1, 24, 30, 31, 29⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
        change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
      rw [hva]
      have hst192 : StoreAccess s (sp1 + 192#64) 16 := hstk.own.w16 12 (by decide)
      refine ⟨⟨hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
        hst192.alias, fun _ => by rw [hsp]; simpa using hstk.own.alignBits 0 (by decide), hst192.wr,
        hstk.own.align16_at 12, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hst192.low⟩,
        fun q hq => hstk.own.inW q (inFoot_sub (off := 192) (m := 16) (n := 224) (by decide) hq), ?_⟩
      intro t rt hw
      have hnotA : ∀ off, off + 8 ≤ 32 → ∀ j < 8, ¬ InFoot (sp1 + 192#64) 16 (aPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
        intro off hoff j hj h; apply inv_own_not_foot (hdisjAS (off + j) (by omega))
        have h' := inFoot_sub (off := 192) (m := 16) (n := 224) (by decide) h
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using h'
      refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.sp.trans hsp,
        fun reg hreg h19 _ => rt.gpr ▸ hcal reg hreg h19,
        by rw [← hd0]; exact word64At_of_pairPost_lo rt,
        by rw [← hd1]; simpa only [BitVec.add_assoc, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] using word64At_of_pairPost_hi rt,
        hstk.carry hw,
        ⟨word64At_frame_of_pairPost rt (by omega) (by simpa [BitVec.add_zero] using hnotA 0 (by decide)) ha.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 8 (by decide)) ha.2.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 16 (by decide)) ha.2.2.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 24 (by decide)) ha.2.2.2⟩,
        fun q hlo hnotR hnotS => by
          rw [rt.frame q hlo.low (fun h => inv_own_not_foot hnotS (inFoot_sub (off := 192) (m := 16) (n := 224) (by decide) h)),
              el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
    -- 2: add x29, sp, #192
    have h2 : Contract E (pcAt base 2) (pcAt base 3)
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 2 (by decide) (by decide)
      have hnext := hlinks.code 3 (by decide) (by decide)
      have hcont := inv_cont (i := 2) (by decide)
      have hnr := (inv_facts (i := 2) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base 2) ?_
      intro s _ cur ⟨hx0, hx1, hsp, hcal, hw29, hw30, hstk, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 192, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have hsLow := hstk.own.low
      refine ⟨29, _, _, t, rt, fun hw => ⟨
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx0],
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx1],
        by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
           unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
           simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
           change s.regs.SP_EL0 + 192#64 = sp1 + 192#64; rw [hsp],
        rt.out.2.2.2.1.trans hsp,
        fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne_inv _ hreg (by change reg ≠ 29; omega), hcal reg hreg h19 h29],
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        hstk.carry hw, inv_feMemAt_noWrite hframe haLow ha,
        fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
    -- 3: stp x20, x19, [sp, #208]
    have h3 : Contract E (pcAt base 3) (pcAt base 4)
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 3 (by decide) (by decide)
      have hnext := hlinks.code 4 (by decide) (by decide)
      have hcont := inv_cont (i := 3) (by decide)
      have hnr := (inv_facts (i := 3) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 3) ⟨1, 26, 19, 31, 20⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx0, hx1, hx29, hsp, hcal, hw29, hw30, hstk, ha, hmem0⟩
      have hva : pairVa ⟨1, 26, 19, 31, 20⟩ s = sp1 + 208#64 := by change s.regs.SP_EL0 + 208#64 = _; rw [hsp]
      have hd0 : storeData 64 (⟨1, 26, 19, 31, 20⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[20] := by
        change s.regs.gpr[20] = _; exact hcal 20 (by decide) (by decide) (by decide)
      have hd1 : storeData 64 (⟨1, 26, 19, 31, 20⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[19] := by
        change s.regs.gpr[19] = _; exact hcal 19 (by decide) (by decide) (by decide)
      rw [hva]
      have hst208 : StoreAccess s (sp1 + 208#64) 16 := hstk.own.w16 13 (by decide)
      refine ⟨⟨hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
        hst208.alias, fun _ => by rw [hsp]; simpa using hstk.own.alignBits 0 (by decide), hst208.wr,
        hstk.own.align16_at 13, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hst208.low⟩,
        fun q hq => hstk.own.inW q (inFoot_sub (off := 208) (m := 16) (n := 224) (by decide) hq), ?_⟩
      intro t rt hw
      have hsLow := hstk.own.low
      have hnotS : ∀ off, off + 8 ≤ 208 → ∀ j < 8, ¬ InFoot (sp1 + 208#64) 16 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
        intro off hoff j hj ⟨k, hk, heq⟩
        have hL : (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hR : (sp1 + 208#64 + BitVec.ofNat 64 k).toNat < 2 ^ 55 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hnat := tagEq_low_toNat hL hR heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
      have hnotA : ∀ off, off + 8 ≤ 32 → ∀ j < 8, ¬ InFoot (sp1 + 208#64) 16 (aPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
        intro off hoff j hj h; apply inv_own_not_foot (hdisjAS (off + j) (by omega))
        have h' := inFoot_sub (off := 208) (m := 16) (n := 224) (by decide) h
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using h'
      refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.gpr ▸ hx29, rt.sp.trans hsp,
        fun reg hreg h21 h29 => rt.gpr ▸ hcal reg hreg (by omega) h29,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotS 192 (by decide)) hw29,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotS 200 (by decide)) hw30,
        by rw [← hd0]; exact word64At_of_pairPost_lo rt,
        by rw [← hd1]; simpa only [BitVec.add_assoc, show (208#64 : BitVec 64) + 8#64 = 216#64 by decide] using word64At_of_pairPost_hi rt,
        hstk.carry hw,
        ⟨word64At_frame_of_pairPost rt (by omega) (by simpa [BitVec.add_zero] using hnotA 0 (by decide)) ha.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 8 (by decide)) ha.2.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 16 (by decide)) ha.2.2.1,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (hnotA 24 (by decide)) ha.2.2.2⟩,
        fun q hlo hnotR hnotS' => by
          rw [rt.frame q hlo.low (fun h => inv_own_not_foot hnotS' (inFoot_sub (off := 208) (m := 16) (n := 224) (by decide) h)),
              el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS']⟩
    -- 4: orr x20, xzr, x0
    have h4 : Contract E (pcAt base 4) (pcAt base 5)
        (fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[20] = rPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 4 (by decide) (by decide)
      have hnext := hlinks.code 5 (by decide) (by decide)
      have hcont := inv_cont (i := 4) (by decide)
      have hnr := (inv_facts (i := 4) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base 4) ?_
      intro s _ cur ⟨hx0, hx1, hx29, hsp, hcal, hw29, hw30, hw20, hw19, hstk, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 0, 0, 31, 20⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have hsLow := hstk.own.low
      refine ⟨20, _, _, t, rt, fun hw => ⟨
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx1],
        by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
           change (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) ||| (IsaWitness.Release.Export.KitL1.rd64G 0 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< 0)) = rPtr
           rw [BitVec.shiftLeft_zero]
           simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
             ite_eq_right (by decide : (0 : BitVec 5).toNat ≠ 31),
             Vector.getElem?_eq_getElem (by decide : (0 : BitVec 5).toNat < 31), Option.getD_some]
           rw [gprVec_projRegs_bv s 0 0 (by decide) rfl, hx0, BitVec.zero_or],
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx29],
        rt.out.2.2.2.1.trans hsp,
        fun reg hreg h21 h29 => by rw [rt.out.2.1, setIfInBounds_ne_inv _ hreg (by change reg ≠ 20; omega), hcal reg hreg h21 h29],
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19,
        hstk.carry hw, inv_feMemAt_noWrite hframe haLow ha,
        fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
    -- 5: sub x0, x29, #32
    have h5 : Contract E (pcAt base 5) (pcAt base 6)
        (fun s => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[20] = rPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => s.regs.gpr[0] = invSlotPtr aPtr sp1 1 ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[20] = rPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
      have hmem := hlinks.code 5 (by decide) (by decide)
      have hnext := hlinks.code 6 (by decide) (by decide)
      have hcont := inv_cont (i := 5) (by decide)
      have hnr := (inv_facts (i := 5) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont (inv_pcAt_succ base 5) ?_
      intro s _ cur ⟨hx1, hx20, hx29, hsp, hcal, hw29, hw30, hw20, hw19, hstk, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := subGpr cur.ready (cur.guard hcont hnr) ⟨1, 0, 29, 32, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have hsLow := hstk.own.low
      refine ⟨0, _, _, t, rt, fun hw => ⟨
        by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
           unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
           simp only [dite_eq_left (by decide : (29 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
           change s.regs.gpr[29] - 32#64 = invSlotPtr aPtr sp1 1; rw [hx29]; exact hfpEq.1,
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx1],
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx20],
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx29],
        rt.out.2.2.2.1.trans hsp,
        fun reg hreg h21 h29 => by rw [rt.out.2.1, setIfInBounds_ne_inv _ hreg (by change reg ≠ 0; omega), hcal reg hreg h21 h29],
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19,
        hstk.carry hw, inv_feMemAt_noWrite hframe haLow ha,
        fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
    -- 6: orr x19, xzr, x1
    obtain ⟨blW7, blImm7, hbl7⟩ := hlinks.sqr 7 (by decide)
    have h6 : Contract E (pcAt base 6) (pcAt base 7)
        (fun s => s.regs.gpr[0] = invSlotPtr aPtr sp1 1 ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[20] = rPtr ∧ s.regs.gpr[29] = sp1 + 192#64 ∧ s.regs.SP_EL0 = sp1 ∧
          (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
          Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
          Word64At s (sp1 + 208#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 216#64) s₀.regs.gpr[19] ∧
          InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s aPtr a ∧
          (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
        (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 0) (invEnv a 0) ∧
          s.regs.gpr[0] = invSlotPtr aPtr sp1 1 ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 0) := by
      have hmem := hlinks.code 6 (by decide) (by decide)
      have hcont := inv_cont (i := 6) (by decide)
      have hnr := (inv_facts (i := 6) (by decide)).nr
      refine step_reg_contract good hdet hmem hbl7.mem hcont (inv_pcAt_succ base 6) ?_
      intro s _ cur ⟨hx0, hx1, hx20, hx29, hsp, hcal, hw29, hw30, hw20, hw19, hstk, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 1, 0, 31, 19⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have hsLow := hstk.own.low
      refine ⟨19, _, _, t, rt, fun hw => ⟨
        ⟨by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
            change (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) ||| (IsaWitness.Release.Export.KitL1.rd64G 1 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< 0)) = aPtr
            rw [BitVec.shiftLeft_zero]
            simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
              ite_eq_right (by decide : (1 : BitVec 5).toNat ≠ 31),
              Vector.getElem?_eq_getElem (by decide : (1 : BitVec 5).toNat < 31), Option.getD_some]
            rw [gprVec_projRegs_bv s 1 1 (by decide) rfl, hx1, BitVec.zero_or],
         by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx20],
         by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx29],
         rt.out.2.2.2.1.trans hsp,
         fun reg hreg h21 h29 => by rw [rt.out.2.1, setIfInBounds_ne_inv _ hreg (by change reg ≠ 19; omega), hcal reg hreg h21 h29],
         word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
         word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
         word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20,
         word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19,
         hstk.carry hw,
         fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩,
        fun k _ hk => by subst hk; exact inv_feMemAt_noWrite hframe haLow ha,
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx0],
        by rw [rt.out.2.1, setIfInBounds_ne_inv _ (by omega) (by decide), hx1]; rfl⟩⟩
    -- 7: bl ct_fe_sqr(x2, a)
    have h7 := inv_step_bl_sqr good hdet hbl7 (inv_retSite_of_links hlinks (by decide) (by decide)) haLow (dst := 1) (src := 0) (by decide) (by decide) (by decide) (live := invLive 0) (env := invEnv a 0) rfl hsqr
    exact Contract.seq h0 (Contract.seq h1 (Contract.seq h2 (Contract.seq h3 (Contract.seq h4 (Contract.seq h5 (Contract.seq h6 h7))))))
  have hChain : Contract E (pcAt base 8) (pcAt base 119)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 1) (invEnv a 1))
      (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 29) (invEnv a 29)) :=
    Contract.seq (inv_chain_2_10 E good hdet base sqrTarget sqrNTarget mulTarget hlinks rPtr aPtr sp1 a s₀ haLow hsqr hsqrN hmulSlot)
      (Contract.seq (inv_chain_11_20 E good hdet base sqrTarget sqrNTarget mulTarget hlinks rPtr aPtr sp1 a s₀ haLow hsqr hsqrN hmulSlot)
        (inv_chain_21_29 E good hdet base sqrTarget sqrNTarget mulTarget hlinks rPtr aPtr sp1 a s₀ haLow hsqr hsqrN hmulSlot))
  refine Contract.seq (Contract.seq hPro hChain) ?_
  -- Call 30 (119..123): bl ct_fe_mul(rPtr, t1, a)
  refine Contract.seq (by
    obtain ⟨blW, blImm, hbl⟩ := hlinks.mul 122 (by decide)
    have h119 : Contract E (pcAt base 119) (pcAt base 120) (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 29) (invEnv a 29)) (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ InvSlots t aPtr sp1 (invLive 29) (invEnv a 29) ∧ t.regs.gpr[1] = invSlotPtr aPtr sp1 4) := Contract.conseq (fun _ ⟨hf, hsl⟩ => ⟨hf, hsl, trivial⟩)
      (inv_step_addSp good hdet (i := 119) (by decide) (hlinks.code 119 (by decide) (by decide))
        (hlinks.code 120 (by decide) (by decide)) haLow 1 64 (by decide) (by decide +kernel) (by decide +kernel)
        (Keep := fun _ => True) (fun _ _ _ _ => trivial))
      (fun _ ⟨hf, hsl, h, _⟩ => ⟨hf, hsl, hspEq.2.1 ▸ h⟩)
    have h120 := inv_step_orrReg good hdet (rPtr := rPtr) (aPtr := aPtr) (sp1 := sp1) (s₀ := s₀) (v := rPtr) (live := invLive 29) (env := invEnv a 29) (i := 120) (by decide) (hlinks.code 120 (by decide) (by decide))
      (hlinks.code 121 (by decide) (by decide)) haLow 20 0 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ hf => hf.x20) (Keep := fun s => s.regs.gpr[1] = invSlotPtr aPtr sp1 4)
      (fun _ _ hg h1 => by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1])
    have h121 := inv_step_orrReg good hdet (rPtr := rPtr) (aPtr := aPtr) (sp1 := sp1) (s₀ := s₀) (v := aPtr) (live := invLive 29) (env := invEnv a 29) (i := 121) (by decide) (hlinks.code 121 (by decide) (by decide))
      hbl.mem haLow 19 2 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ hf => hf.x19) (Keep := fun s => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 4)
      (fun _ _ hg ⟨h0, h1⟩ => ⟨by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h0],
        by rw [hg, setIfInBounds_ne_inv _ (by omega) (by decide), h1]⟩)
    have h122 : Contract E (pcAt base 122) (pcAt base 123)
        (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ InvSlots s aPtr sp1 (invLive 29) (invEnv a 29) ∧
          s.regs.gpr[2] = aPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = invSlotPtr aPtr sp1 4)
        (fun t => InvFrame E rPtr aPtr sp1 s₀ t ∧ FeMemAt t rPtr (feInvLimbs a)) := by
      rw [← inv_pcAt_succ base 122]
      refine CalleeFrame.compose_bl_call good hdet hbl ?_
        (inv_pcAt_succ base 122 ▸ hmulOut (invEnv a 29 4) a) ?_
      · intro s u hpcS ⟨hf, hslots, h2, h0, h1⟩ ru hw _
        have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
        have hsLow := hf.stk.own.low
        have h4live : FeMemAt s (invSlotPtr aPtr sp1 4) (invEnv a 29 4) := hslots 4 (by decide) (invLive_check 29 (by decide) 4 (by decide))
        have h0live : FeMemAt s aPtr a := by
          have := hslots 0 (by decide) (invLive_check 29 (by decide) 0 (by decide))
          rw [invEnv_slot0_29 a] at this; exact this
        refine ⟨
          by rw [ru.gpr, Vector.getElem_set]; exact h0,
          by rw [ru.gpr, Vector.getElem_set]; exact h1,
          by rw [ru.gpr, Vector.getElem_set]; exact h2,
          by rw [ru.gpr, Vector.getElem_set_self, hpcS],
          ⟨by rw [ru.gpr, Vector.getElem_set]; exact hf.x19,
           by rw [ru.gpr, Vector.getElem_set]; exact hf.x20,
           by rw [ru.gpr, Vector.getElem_set]; exact hf.x29,
           ru.sp.trans hf.sp,
           fun reg hreg h21 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hf.callee reg hreg h21 h29,
           word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
           word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
           word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
           word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
           hf.stk.carry hw,
           fun q hlo hnotR hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]⟩,
          inv_feMemAt_noWrite hframe (invSlotPtr_low haLow hsLow (k := 4) (by decide)) h4live,
          inv_feMemAt_noWrite hframe haLow h0live⟩
      · intro t ⟨hf, hfe⟩
        have heq : feMul (invEnv a 29 4) a = feInvLimbs a := feInvLimbs_eq_mul29 a
        exact ⟨hf, heq ▸ hfe⟩
    exact Contract.seq h119 (Contract.seq h120 (Contract.seq h121 h122))) ?_
  -- Epilogue (123..126): restore x20/x19, x29/x30, sp += 224
  have h123 : Contract E (pcAt base 123) (pcAt base 124)
      (fun s => InvFrame E rPtr aPtr sp1 s₀ s ∧ FeMemAt s rPtr (feInvLimbs a))
      (fun s => s.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
        InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s rPtr (feInvLimbs a) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
    have hmem := hlinks.code 123 (by decide) (by decide)
    have hnext := hlinks.code 124 (by decide) (by decide)
    have hcont := inv_cont (i := 123) (by decide)
    have hnr := (inv_facts (i := 123) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 123) ⟨1, 26, 19, 31, 20⟩ ?_
    intro s _ cur ⟨hf, hfe⟩
    refine ⟨s₀.regs.gpr[20], s₀.regs.gpr[19], ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      fun _ => by rw [hf.sp]; exact by simpa using hf.stk.own.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 26, 19, 31, 20⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 26, 19, 31, 20⟩ = sp1 + 208#64 := by
        change s.regs.SP_EL0 + 208#64 = _; rw [hf.sp]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hf.w20
        (by simpa only [BitVec.add_assoc, show (208#64 : BitVec 64) + 8#64 = 216#64 by decide] using hf.w19)
        (fun j hj => by
          have := hf.stk.own.normal (208 + j) (by omega)
          simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
        (by have := hf.stk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro t rt hw
      have hsLow := hf.stk.own.low
      refine ⟨rt.sp.trans hf.sp,
        fun reg hreg h19 h29 => by
          by_cases h19eq : reg = 19
          · subst h19eq; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
          · by_cases h20eq : reg = 20
            · subst h20eq; rw [rt.gpr, setIfInBounds_ne_inv _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
            · rw [rt.gpr, setIfInBounds_ne_inv _ hreg (by change reg ≠ 19; omega),
                  setIfInBounds_ne_inv _ hreg (by change reg ≠ 20; omega)]
              exact hf.callee reg hreg (by omega) h29,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
        hf.stk.carry hw, inv_feMemAt_noWrite rt.frame hrLow hfe,
        fun q hlo hnotR hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hf.memFrame q hlo hnotR hnotS]⟩
  have h124 : Contract E (pcAt base 124) (pcAt base 125)
      (fun s => s.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At s (sp1 + 192#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 200#64) s₀.regs.gpr[30] ∧
        InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s rPtr (feInvLimbs a) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
      (fun s => s.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s rPtr (feInvLimbs a) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q)) := by
    have hmem := hlinks.code 124 (by decide) (by decide)
    have hnext := hlinks.code 125 (by decide) (by decide)
    have hcont := inv_cont (i := 124) (by decide)
    have hnr := (inv_facts (i := 124) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 124) ⟨1, 24, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hsp, hcal, hw29, hw30, hstk, hfe, hmem0⟩
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30], ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      fun _ => by rw [hsp]; exact by simpa using hstk.own.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 24, 30, 31, 29⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 24, 30, 31, 29⟩ = sp1 + 192#64 := by
        change s.regs.SP_EL0 + 192#64 = _; rw [hsp]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hw29
        (by simpa only [BitVec.add_assoc, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] using hw30)
        (fun j hj => by
          have := hstk.own.normal (192 + j) (by omega)
          simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
        (by have := hstk.own.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro t rt hw
      refine ⟨rt.sp.trans hsp,
        fun reg hreg h19 => by
          by_cases h30 : reg = 30
          · subst h30; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
          · by_cases h29 : reg = 29
            · subst h29; rw [rt.gpr, setIfInBounds_ne_inv _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
            · rw [rt.gpr, setIfInBounds_ne_inv _ hreg (by change reg ≠ 30; omega),
                  setIfInBounds_ne_inv _ hreg (by change reg ≠ 29; omega)]
              exact hcal reg hreg h19 (by omega),
        hstk.carry hw, inv_feMemAt_noWrite rt.frame hrLow hfe,
        fun q hlo hnotR hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
  have h125 : Contract E (pcAt base 125) (pcAt base (count - 1))
      (fun s => s.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        InvAccess E s rPtr aPtr sp1 ∧ FeMemAt s rPtr (feInvLimbs a) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 144#64) 368 q → el0ReadByte? s q = el0ReadByte? s₀ q))
      (InvPost E rPtr aPtr sp1 a s₀) := by
    have hmem := hlinks.code 125 (by decide) (by decide)
    have hnext := hlinks.code 126 (by decide) (by decide)
    have hcont := inv_cont (i := 125) (by decide)
    have hnr := (inv_facts (i := 125) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont (inv_pcAt_succ base 125) ?_
    intro s _ cur ⟨hsp, hcal, hstk, hfe, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 224, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hsp' : t.regs.SP_EL0 = sp1 + 224#64 := by
      rw [rt.sp]; unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
      change s.regs.SP_EL0 + 224#64 = sp1 + 224#64; rw [hsp]
    refine ⟨_, t, rt, fun hw => ⟨hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      hstk.carry hw, inv_feMemAt_noWrite (fun q _ => rt.frame q) hrLow hfe,
      fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
  exact Contract.seq h123 (Contract.seq h124 h125)

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
