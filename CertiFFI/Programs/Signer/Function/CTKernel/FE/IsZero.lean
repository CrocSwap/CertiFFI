/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
public import CertiFFI.Card.Walk.Subs

/-! Binary-to-math functional correctness contract for `ct_fe_is_zero` (19w straight-line,
1 `bl` call to `ct_fe_norm`, 48B stack frame `[sp1, sp1 + 48)`). Joins generated
`CtFeIsZeroWalk.walk_run` with `FE.Spec.{feIsZero, feIsZero_spec}` via `NormCalleeContract`. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZero
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem isz_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem isz_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt isz_checked hi

private theorem isz_op_plain {i : Nat} (hi : i < 18) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => exact ⟨rfl, rfl⟩
  | _ + 18, h => omega

private theorem isz_cont {i : Nat} (hi : i < 18) : Continues (words i) := by
  have f := isz_facts (Nat.lt_trans hi (by decide : 18 < count))
  have ⟨htls, hloc⟩ := isz_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem isz_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem isz_isAligned_add16 {ptr : BitVec 64}
    (hal : IsaWitness.Std.Mem.Store.isAligned ptr 16 = true) (k : Nat) :
    IsaWitness.Std.Mem.Store.isAligned (ptr + BitVec.ofNat 64 (16 * k)) 16 = true := by
  unfold IsaWitness.Std.Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h64 : (ptr.toNat + (16 * k) % 2 ^ 64) % 2 ^ 64 % 16 = (ptr.toNat + 16 * k) % 16 := by
    have h1 : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h1]; omega
  rw [h64]; omega

private theorem isz_writeGuard16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {sp1 : BitVec 64} {k : Nat} (hk : k < 3)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hsp : s.regs.SP_EL0 = sp1) (hstk : CalleeFrame.StackBudget E s sp1 48) :
    WriteGuard s w 31#5 (sp1 + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hacc := hstk.w16 k (by omega)
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun _ => by rw [hsp]; simpa using hstk.alignBits 0 (by decide), hacc.wr,
    hstk.align16_at k, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hacc.low⟩

private theorem isz_disj_slot16 {sp1 : BitVec 64} (hlow : sp1.toNat + 48 ≤ 2 ^ 55)
    {k₁ k₂ : Nat} (hk₁ : k₁ < 3) (hk₂ : k₂ < 3) (hne : k₁ ≠ k₂) {sub : Nat} (hsub : sub ≤ 8) :
    ∀ j < 8, ¬ InFoot (sp1 + BitVec.ofNat 64 (16 * k₁)) 16
      (sp1 + BitVec.ofNat 64 (16 * k₂ + sub) + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have ha : (sp1 + BitVec.ofNat 64 (16 * k₂ + sub) + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : (sp1 + BitVec.ofNat 64 (16 * k₁) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat ha hb heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

private theorem isz_disj_aPtr {sp1 aPtr : BitVec 64}
    (hdisjA : ∀ j < 32, ¬ InFoot sp1 48 (aPtr + BitVec.ofNat 64 j))
    {k : Nat} (hk : k < 3) {off : Nat} (hoff : off + 8 ≤ 32) :
    ∀ j < 8, ¬ InFoot (sp1 + BitVec.ofNat 64 (16 * k)) 16
      (aPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj hinf
  have h1 := hdisjA (off + j) (by omega)
  have haddr : aPtr + BitVec.ofNat 64 (off + j) = aPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr] at h1
  exact h1 (inFoot_sub (by omega) hinf)

private theorem setIfInBounds_ne_isz (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

private theorem or_limbs_zero_iff (n : Limbs4) :
    ((n.d1 ||| n.d0) ||| (n.d2 ||| n.d3) = 0#64) ↔ n.val = 0 := by
  have hbit : ∀ x y : BitVec 64, (x ||| y = 0#64) ↔ x = 0#64 ∧ y = 0#64 := by
    intro x y
    constructor
    · intro h
      constructor
      · apply BitVec.eq_of_getElem_eq; intro i hi
        have h1 := congrArg (fun v : BitVec 64 => v[i]) h
        simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1
        simp only [BitVec.getElem_zero, h1.1]
      · apply BitVec.eq_of_getElem_eq; intro i hi
        have h1 := congrArg (fun v : BitVec 64 => v[i]) h
        simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1
        simp only [BitVec.getElem_zero, h1.2]
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hbit, hbit, hbit]
  unfold Limbs4.val
  constructor
  · rintro ⟨⟨h1, h0⟩, ⟨h2, h3⟩⟩
    rw [h0, h1, h2, h3]; rfl
  · intro hv
    have h0 := n.d0.isLt; have h1 := n.d1.isLt; have h2 := n.d2.isLt; have h3 := n.d3.isLt
    exact ⟨⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)⟩,
           ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)⟩⟩

private theorem or_norm_eq_feIsZero (a : Limbs4) :
    let n := feNorm a
    (if ((n.d1 ||| n.d0) ||| (n.d2 ||| n.d3)) = 0#64 then 1#64 else 0#64) = feIsZero a := by
  dsimp only
  rw [feIsZero_spec]
  have hiff := or_limbs_zero_iff (feNorm a)
  rw [feNorm_val] at hiff
  by_cases h : ((feNorm a).d1 ||| (feNorm a).d0) ||| ((feNorm a).d2 ||| (feNorm a).d3) = 0#64
  · have hz : a.val % feP = 0 := hiff.mp h
    simp only [h, hz, ↓reduceIte]
  · have hnz : a.val % feP ≠ 0 := fun hz => h (hiff.mpr hz)
    simp only [h, hnz, ↓reduceIte]

private theorem holdsU_1 (u : UserRegs) : IsaWitness.Release.Export.KitL1.holdsU 1 u = (u.z == 0#1) := by
  have hz2 : u.z = 0#1 ∨ u.z = 1#1 := by
    have hlt := u.z.isLt
    by_cases h0 : u.z.toNat = 0
    · left; exact BitVec.eq_of_toNat_eq (by simp [h0])
    · right; exact BitVec.eq_of_toNat_eq (by simp; omega)
  rcases hz2 with h | h <;> (unfold IsaWitness.Release.Export.KitL1.holdsU; rw [h]; rfl)

private theorem csinc_cset_eq (s : State) (hel : s.regs.PSTATE.EL = 0#2) (x : BitVec 64)
    (hZ : s.regs.PSTATE.Z = BitVec.ofBool (x == 0#64)) :
    IsaWitness.Release.Export.KitL1.selectU true false (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨0, 31, 1, 31, 0⟩)
      (projRegs s) = if x = 0#64 then 1#64 else 0#64 := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hz : (projRegs s).z = s.regs.PSTATE.Z := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s hel).2.1
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨0, 31, 1, 31, 0⟩).condition (projRegs s) =
      (BitVec.ofBool (x == 0#64) == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 1 (projRegs s) = _
    rw [holdsU_1, hz, hZ]
  by_cases hx : x = 0#64
  · subst hx
    simp only [beq_self_eq_true, BitVec.ofBool_true] at hholds
    rw [hholds]; simp only [↓reduceIte]; rfl
  · have hbeq : (x == 0#64) = false := beq_false_of_ne hx
    rw [hbeq] at hholds
    simp only [BitVec.ofBool_false] at hholds
    rw [hholds]; simp only [hx, ↓reduceIte]; rfl

/-- Callee-contract shape for `ct_fe_norm` at `normTarget` returning to `retPC` (with `x0 = sp1`, `SP = sp1`),
stated as a genuine `Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def NormOnStackCalleeContract (E : Env) (normTarget retPC sp1 : BitVec 64)
    (a : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun u =>
      u.regs.gpr[0] = sp1 ∧ u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At u (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E u sp1 48 ∧ FeMemAt u sp1 a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t sp1 48 ∧ FeMemAt t sp1 (feNorm a) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

def IsZeroState (E : Env) (aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = aPtr ∧ s.regs.SP_EL0 = sp1 + 48#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧ FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => s.regs.gpr[0] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧ FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 2 => s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 5 => s.regs.gpr[0] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      FeReadAccess s aPtr ∧ CalleeFrame.StackBudget E s sp1 48 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 6 => s.regs.gpr[8] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 7 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[8] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 8 => s.regs.gpr[0] = sp1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s sp1 48 ∧ FeMemAt s sp1 a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 9 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s sp1 48 ∧ FeMemAt s sp1 (feNorm a) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 10 => s.regs.gpr[8] = (feNorm a).d0 ∧ s.regs.gpr[9] = (feNorm a).d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 16#64) (feNorm a).d2 ∧ Word64At s (sp1 + 24#64) (feNorm a).d3 ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 11 => s.regs.gpr[8] = (feNorm a).d0 ∧ s.regs.gpr[9] = (feNorm a).d1 ∧
      s.regs.gpr[10] = (feNorm a).d2 ∧ s.regs.gpr[11] = (feNorm a).d3 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 12 => s.regs.gpr[8] = (feNorm a).d0 ∧ s.regs.gpr[9] = (feNorm a).d1 ∧
      s.regs.gpr[10] = (feNorm a).d2 ∧ s.regs.gpr[11] = (feNorm a).d3 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 13 => s.regs.gpr[8] = ((feNorm a).d1 ||| (feNorm a).d0) ∧
      s.regs.gpr[10] = (feNorm a).d2 ∧ s.regs.gpr[11] = (feNorm a).d3 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 14 => s.regs.gpr[8] = ((feNorm a).d1 ||| (feNorm a).d0) ∧
      s.regs.gpr[9] = ((feNorm a).d2 ||| (feNorm a).d3) ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 15 => s.regs.gpr[8] = (((feNorm a).d1 ||| (feNorm a).d0) ||| ((feNorm a).d2 ||| (feNorm a).d3)) ∧
      s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 16 => s.regs.PSTATE.Z = BitVec.ofBool ((((feNorm a).d1 ||| (feNorm a).d0) ||| ((feNorm a).d2 ||| (feNorm a).d3)) == 0#64) ∧
      s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 17 => s.regs.gpr[0] = feIsZero a ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.gpr[0] = feIsZero a ∧ s.regs.SP_EL0 = sp1 + 48#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 48 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 48 q → el0ReadByte? s q = el0ReadByte? s₀ q)

/-- Full binary-to-math `Region.Contract` for `ct_fe_is_zero` (entry `pcAt base 0` to `ret` at `pcAt base 18`). -/
theorem ct_fe_is_zero_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base normTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 8 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 8) normTarget blW blImm)
    (aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (hdisjA : ∀ j < 32, ¬ InFoot sp1 48 (aPtr + BitVec.ofNat 64 j))
    (hnorm : NormOnStackCalleeContract E normTarget (pcAt base 9) sp1 a s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => IsZeroState E aPtr sp1 a s₀ s 0)
      (fun t => IsZeroState E aPtr sp1 a s₀ t 18) := by
  refine walk_run E base (fun i s => IsZeroState E aPtr sp1 a s₀ s i) ?_
  intro i hi
  have hi18 : i < 18 := by change i + 1 < 19 at hi; omega
  have hpc := isz_pcAt_succ base i
  match i, hi18 with
  | 0, _ => -- sub sp, sp, #48
    have hmem := hcode 0 (by decide) (by decide)
    have hnext := hcode 1 (by decide) (by decide)
    have hcont := isz_cont (i := 0) (by decide)
    have hnr := (isz_facts (i := 0) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hsp, hcal, haRead, hstk, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := subSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 48, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hsp' : t.regs.SP_EL0 = sp1 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
      change s.regs.SP_EL0 - 48#64 = sp1; rw [hsp]; bv_omega
    have haLow := haRead.low
    refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      haRead.carry hw, hstk.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
  | 1, _ => -- ldp x8, x9, [x0, #0]
    have hmem := hcode 1 (by decide) (by decide)
    have hnext := hcode 2 (by decide) (by decide)
    have hcont := isz_cont (i := 1) (by decide)
    have hnr := (isz_facts (i := 1) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 0, 8⟩ ?_
    intro s _ cur ⟨hx0, hsp, hcal, haRead, hstk, ha, hmem0⟩
    refine ⟨a.d0, a.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      by intro h; simp at h, ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 9, 0, 8⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 0, 9, 0, 8⟩ = aPtr := by
        change s.regs.gpr[0] + 0#64 = aPtr; rw [hx0, BitVec.add_zero]
      rw [hbase]
      exact ldpView_of_word64At cur.sep ha.1 ha.2.1
        (fun j hj => haRead.normal j (by omega)) (by have := haRead.low; omega)
    · intro t rt hw
      have haLow := haRead.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), hx0],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        rt.sp.trans hsp,
        fun reg hreg h19 => by rw [rt.gpr, setIfInBounds_ne_isz _ hreg (by change reg ≠ 9; omega), setIfInBounds_ne_isz _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19],
        haRead.carry hw, hstk.carry hw,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2,
        fun q hlo => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo]⟩
  | 2, _ => -- stp x29, x30, [sp, #32]
    have hmem := hcode 2 (by decide) (by decide)
    have hnext := hcode 3 (by decide) (by decide)
    have hcont := isz_cont (i := 2) (by decide)
    have hnr := (isz_facts (i := 2) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, h8, h9, hsp, hcal, haRead, hstk, ha2, ha3, hmem0⟩
    have hva : pairVa ⟨1, 4, 30, 31, 29⟩ s = sp1 + BitVec.ofNat 64 (16 * 2) := by
      change s.regs.SP_EL0 + 32#64 = sp1 + 32#64; rw [hsp]
    have hd1 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[29] := by
      change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
    have hd2 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
      change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
    rw [hva]
    refine ⟨isz_writeGuard16 (k := 2) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.inW q (inFoot_sub (by change 16 * 2 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    have haLow := haRead.low
    refine ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, h8], by rw [rt.gpr, h9], rt.sp.trans hsp,
      fun reg hreg h19 _ => by rw [rt.gpr, hcal reg hreg h19],
      by have hw0 := word64At_of_pairPost_lo rt; rw [hd1] at hw0; exact hw0,
      by have hw1 := word64At_of_pairPost_hi rt; rw [hd2] at hw1
         have h40 : sp1 + BitVec.ofNat 64 (16 * 2) + 8#64 = sp1 + 40#64 := by rw [BitVec.add_assoc]; rfl
         rw [h40] at hw1; exact hw1,
      haRead.carry hw, hstk.carry hw,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_aPtr hdisjA (k := 2) (by decide) (off := 16) (by decide)) ha2,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_aPtr hdisjA (k := 2) (by decide) (off := 24) (by decide)) ha3,
      fun q hlo hnot => by
        rw [rt.frame q hlo (fun h => hnot (inFoot_sub (by change 16 * 2 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo]⟩
  | 3, _ => -- add x29, sp, #32
    have hmem := hcode 3 (by decide) (by decide)
    have hnext := hcode 4 (by decide) (by decide)
    have hcont := isz_cont (i := 3) (by decide)
    have hnr := (isz_facts (i := 3) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, h8, h9, hsp, hcal, hw29, hw30, haRead, hstk, ha2, ha3, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 32, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have haLow := haRead.low; have hlow48 := hstk.low
    refine ⟨29, _, _, t, rt, fun hw => ⟨by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), hx0],
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h8],
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h9],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 29; omega), hcal reg hreg h19 h29],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      haRead.carry hw, hstk.carry hw,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
  | 4, _ => -- stp x8, x9, [sp, #0]
    have hmem := hcode 4 (by decide) (by decide)
    have hnext := hcode 5 (by decide) (by decide)
    have hcont := isz_cont (i := 4) (by decide)
    have hnr := (isz_facts (i := 4) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 31, 8⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, h8, h9, hsp, hcal, hw29, hw30, haRead, hstk, ha2, ha3, hmem0⟩
    have hva : pairVa ⟨1, 0, 9, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 0) := by
      change s.regs.SP_EL0 + 0#64 = sp1 + 0#64; rw [hsp]
    have hd1 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d0 := by
      change s.regs.gpr[8] = _; exact h8
    have hd2 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d1 := by
      change s.regs.gpr[9] = _; exact h9
    rw [hva]
    refine ⟨isz_writeGuard16 (k := 0) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.inW q (inFoot_sub (by change 16 * 0 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    have haLow := haRead.low; have hlow48 := hstk.low
    refine ⟨by rw [rt.gpr, hx0], rt.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.gpr, hcal reg hreg h19 h29],
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_slot16 hlow48 (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hw29,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_slot16 hlow48 (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hw30,
      by have hw0 := word64At_of_pairPost_lo rt; rw [hd1] at hw0
         have hz : sp1 + BitVec.ofNat 64 (16 * 0) = sp1 := BitVec.add_zero sp1
         rw [hz] at hw0; exact hw0,
      by have hw1 := word64At_of_pairPost_hi rt; rw [hd2] at hw1
         have hz : sp1 + BitVec.ofNat 64 (16 * 0) + 8#64 = sp1 + 8#64 := by rw [BitVec.add_zero]
         rw [hz] at hw1; exact hw1,
      haRead.carry hw, hstk.carry hw,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_aPtr hdisjA (k := 0) (by decide) (off := 16) (by decide)) ha2,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_aPtr hdisjA (k := 0) (by decide) (off := 24) (by decide)) ha3,
      fun q hlo hnot => by
        rw [rt.frame q hlo (fun h => hnot (inFoot_sub (by change 16 * 0 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 5, _ => -- ldp x8, x10, [x0, #16]
    have hmem := hcode 5 (by decide) (by decide)
    have hnext := hcode 6 (by decide) (by decide)
    have hcont := isz_cont (i := 5) (by decide)
    have hnr := (isz_facts (i := 5) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 0, 8⟩ ?_
    intro s _ cur ⟨hx0, hsp, hcal, hw29, hw30, hs0, hs1, haRead, hstk, ha2, ha3, hmem0⟩
    refine ⟨a.d2, a.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      by intro h; simp at h, ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 10, 0, 8⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 2, 10, 0, 8⟩ = aPtr + 16#64 := by
        change s.regs.gpr[0] + 16#64 = aPtr + 16#64; rw [hx0]
      rw [hbase]
      have ha3' : Word64At s (aPtr + 16#64 + 8#64) a.d3 := by simpa [BitVec.add_assoc] using ha3
      refine ldpView_of_word64At cur.sep ha2 ha3' ?_ (by have := haRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      intro j hj
      have h1 := haRead.normal (16 + j) (by omega)
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
    · intro t rt hw
      have hlow48 := hstk.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        rt.sp.trans hsp,
        fun reg hreg h19 h29 => by rw [rt.gpr, setIfInBounds_ne_isz _ hreg (by change reg ≠ 10; omega), setIfInBounds_ne_isz _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19 h29],
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        word64At_frame_of_noWrite rt.frame (by omega) hs0,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hs1,
        hstk.carry hw,
        fun q hlo hnot => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 6, _ => -- add x0, sp, #0
    have hmem := hcode 6 (by decide) (by decide)
    have hnext := hcode 7 (by decide) (by decide)
    have hcont := isz_cont (i := 6) (by decide)
    have hnr := (isz_facts (i := 6) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨h8, h10, hsp, hcal, hw29, hw30, hs0, hs1, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 0, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hlow48 := hstk.low
    refine ⟨0, _, _, t, rt, fun hw => ⟨?_,
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h8],
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h10],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 0; omega), hcal reg hreg h19 h29],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      word64At_frame_of_noWrite hframe (by omega) hs0,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hs1,
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
    simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
    change s.regs.SP_EL0 + 0#64 = sp1; rw [hsp, BitVec.add_zero]
  | 7, _ => -- stp x8, x10, [sp, #16]
    have hmem := hcode 7 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := isz_cont (i := 7) (by decide)
    have hnr := (isz_facts (i := 7) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 31, 8⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, h8, h10, hsp, hcal, hw29, hw30, hs0, hs1, hstk, hmem0⟩
    have hva : pairVa ⟨1, 2, 10, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 1) := by
      change s.regs.SP_EL0 + 16#64 = sp1 + 16#64; rw [hsp]
    have hd1 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d2 := by
      change s.regs.gpr[8] = _; exact h8
    have hd2 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d3 := by
      change s.regs.gpr[10] = _; exact h10
    rw [hva]
    refine ⟨isz_writeGuard16 (k := 1) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.inW q (inFoot_sub (by change 16 * 1 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    have hlow48 := hstk.low
    refine ⟨by rw [rt.gpr, hx0], rt.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.gpr, hcal reg hreg h19 h29],
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_slot16 hlow48 (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hw29,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (isz_disj_slot16 hlow48 (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hw30,
      hstk.carry hw,
      ⟨word64At_frame_of_pairPost rt (by omega)
         (by simpa [BitVec.add_zero] using isz_disj_slot16 hlow48 (k₁ := 1) (k₂ := 0) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hs0,
       word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (isz_disj_slot16 hlow48 (k₁ := 1) (k₂ := 0) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hs1,
       by have hw2 := word64At_of_pairPost_lo rt; rw [hd1] at hw2; exact hw2,
       by have hw3 := word64At_of_pairPost_hi rt; rw [hd2] at hw3
          have h24 : sp1 + BitVec.ofNat 64 (16 * 1) + 8#64 = sp1 + 24#64 := by rw [BitVec.add_assoc]; rfl
          rw [h24] at hw3; exact hw3⟩,
      fun q hlo hnot => by
        rw [rt.frame q hlo (fun h => hnot (inFoot_sub (by change 16 * 1 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 8, _ => -- bl ct_fe_norm
    rw [← hpc]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (hpc ▸ hnorm) (fun t ht => ht)
    intro s u hpcS ⟨hx0, hsp, hcal, hw29, hw30, hstk, ha, hmem0⟩ ru hw _
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q :=
      fun q _ => ru.frame q
    have hlow48 := hstk.low
    refine ⟨
      by rw [ru.gpr, Vector.getElem_set]; exact hx0,
      by rw [ru.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcS],
      ru.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hcal reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo hnot => by rw [ru.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 9, _ => -- ldp x8, x9, [sp, #0]
    have hmem := hcode 9 (by decide) (by decide)
    have hnext := hcode 10 (by decide) (by decide)
    have hcont := isz_cont (i := 9) (by decide)
    have hnr := (isz_facts (i := 9) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 31, 8⟩ ?_
    intro s _ cur ⟨hsp, hcal, hw29, hw30, hstk, hn, hmem0⟩
    refine ⟨(feNorm a).d0, (feNorm a).d1,
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun _ => by rw [hsp]; exact by simpa using hstk.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 9, 31, 8⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 0, 9, 31, 8⟩ = sp1 := by
        change s.regs.SP_EL0 + 0#64 = sp1; rw [hsp, BitVec.add_zero]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hn.1 hn.2.1
        (fun j hj => hstk.normal j (by omega)) (by have := hstk.low; omega)
    · intro t rt hw
      have hlow48 := hstk.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        rt.sp.trans hsp,
        fun reg hreg h19 h29 => by rw [rt.gpr, setIfInBounds_ne_isz _ hreg (by change reg ≠ 9; omega), setIfInBounds_ne_isz _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19 h29],
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn.2.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn.2.2.2,
        hstk.carry hw,
        fun q hlo hnot => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 10, _ => -- ldp x10, x11, [sp, #16]
    have hmem := hcode 10 (by decide) (by decide)
    have hnext := hcode 11 (by decide) (by decide)
    have hcont := isz_cont (i := 10) (by decide)
    have hnr := (isz_facts (i := 10) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 11, 31, 10⟩ ?_
    intro s _ cur ⟨h8, h9, hsp, hcal, hw29, hw30, hn2, hn3, hstk, hmem0⟩
    refine ⟨(feNorm a).d2, (feNorm a).d3,
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun _ => by rw [hsp]; exact by simpa using hstk.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 11, 31, 10⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 2, 11, 31, 10⟩ = sp1 + 16#64 := by
        change s.regs.SP_EL0 + 16#64 = sp1 + 16#64; rw [hsp]
      rw [hbase]
      have hn3' : Word64At s (sp1 + 16#64 + 8#64) (feNorm a).d3 := by simpa [BitVec.add_assoc] using hn3
      refine ldpView_of_word64At cur.sep hn2 hn3' ?_ (by have := hstk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      intro j hj
      have h1 := hstk.normal (16 + j) (by omega)
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
    · intro t rt hw
      have hlow48 := hstk.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h8],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h9],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        rt.sp.trans hsp,
        fun reg hreg h19 h29 => by rw [rt.gpr, setIfInBounds_ne_isz _ hreg (by change reg ≠ 11; omega), setIfInBounds_ne_isz _ hreg (by change reg ≠ 10; omega), hcal reg hreg h19 h29],
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
        hstk.carry hw,
        fun q hlo hnot => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 11, _ => -- ldp x29, x30, [sp, #32]
    have hmem := hcode 11 (by decide) (by decide)
    have hnext := hcode 12 (by decide) (by decide)
    have hcont := isz_cont (i := 11) (by decide)
    have hnr := (isz_facts (i := 11) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩ ?_
    intro s _ cur ⟨h8, h9, h10, h11, hsp, hcal, hw29, hw30, hstk, hmem0⟩
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30],
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun _ => by rw [hsp]; exact by simpa using hstk.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 4, 30, 31, 29⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 4, 30, 31, 29⟩ = sp1 + 32#64 := by
        change s.regs.SP_EL0 + 32#64 = sp1 + 32#64; rw [hsp]
      rw [hbase]
      have hw30' : Word64At s (sp1 + 32#64 + 8#64) s₀.regs.gpr[30] := by simpa [BitVec.add_assoc] using hw30
      refine ldpView_of_word64At cur.sep hw29 hw30' ?_ (by have := hstk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      intro j hj
      have h1 := hstk.normal (32 + j) (by omega)
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
    · intro t rt hw
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h8],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h9],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h10],
        by rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide), setIfInBounds_ne_isz _ (by omega) (by decide), h11],
        rt.sp.trans hsp, ?_, hstk.carry hw,
        fun q hlo hnot => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
      intro reg hreg h19
      by_cases h29 : reg < 29
      · rw [rt.gpr, setIfInBounds_ne_isz _ hreg (by change reg ≠ 30; omega),
            setIfInBounds_ne_isz _ hreg (by change reg ≠ 29; omega)]
        exact hcal reg hreg h19 h29
      · by_cases heq29 : reg = 29
        · subst heq29; rw [rt.gpr, setIfInBounds_ne_isz _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
        · have heq30 : reg = 30 := by omega
          subst heq30; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
  | 12, _ => -- orr x8, x9, x8
    have hmem := hcode 12 (by decide) (by decide)
    have hnext := hcode 13 (by decide) (by decide)
    have hcont := isz_cont (i := 12) (by decide)
    have hnr := (isz_facts (i := 12) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨h8, h9, h10, h11, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 9, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨8, _, _, t, rt, fun hw => ⟨?_,
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h10],
      by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h11],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold orrValue; rw [orrX_val _ 8 9 8 (by decide) (by decide),
      gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h9, h8]
  | 13, _ => -- orr x9, x10, x11
    have hmem := hcode 13 (by decide) (by decide)
    have hnext := hcode 14 (by decide) (by decide)
    have hcont := isz_cont (i := 13) (by decide)
    have hnr := (isz_facts (i := 13) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨h8, h10, h11, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 10, 9⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨9, _, _, t, rt, fun hw => ⟨by rw [rt.out.2.1, setIfInBounds_ne_isz _ (by omega) (by decide), h8],
      ?_, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 9; omega), hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold orrValue; rw [orrX_val _ 11 10 9 (by decide) (by decide),
      gprVec_projRegs_bv s 10 10 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h10, h11]
  | 14, _ => -- orr x8, x8, x9
    have hmem := hcode 14 (by decide) (by decide)
    have hnext := hcode 15 (by decide) (by decide)
    have hcont := isz_cont (i := 14) (by decide)
    have hnr := (isz_facts (i := 14) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨h8, h9, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 9, 0, 8, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨8, _, _, t, rt, fun hw => ⟨?_, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold orrValue; rw [orrX_val _ 9 8 8 (by decide) (by decide),
      gprVec_projRegs_bv s 8 8 (by decide) rfl, gprVec_projRegs_bv s 9 9 (by decide) rfl, h8, h9]
  | 15, _ => -- cmp x8, #0 (subs xzr, x8, #0)
    have hmem := hcode 15 (by decide) (by decide)
    have hnext := hcode 16 (by decide) (by decide)
    have hcont := isz_cont (i := 15) (by decide)
    have hnr := (isz_facts (i := 15) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨h8, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := subsImm cur.ready (cur.guard hcont hnr) ⟨1, 31, 8, 0, 0⟩
      (by decide +kernel) (by decide +kernel)
    have hZ : t.regs.PSTATE.Z = BitVec.ofBool ((((feNorm a).d1 ||| (feNorm a).d0) ||| ((feNorm a).d2 ||| (feNorm a).d3)) == 0#64) := by
      rw [rt.out.2.2.1.2.1]
      change Sail.BitVec.extractLsb (AddWithCarry s.regs.gpr[8] (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 0#64)
        (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).2 2 2 = _
      rw [IsaWitness.Release.Export.KitL1.sub64_flags, h8, BitVec.sub_zero]
      have hbit : ∀ (x y z w : BitVec 1), Sail.BitVec.extractLsb (x +++ y +++ z +++ w) 2 2 = y := by decide
      rw [hbit]; rfl
    refine ⟨31, _, _, t, rt, fun hw => ⟨hZ, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 31; omega), hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
  | 16, _ => -- cset w0, eq (csinc w0, wzr, wzr, ne)
    have hmem := hcode 16 (by decide) (by decide)
    have hnext := hcode 17 (by decide) (by decide)
    have hcont := isz_cont (i := 16) (by decide)
    have hnr := (isz_facts (i := 16) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hZ, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := csinc cur.ready (cur.guard hcont hnr) ⟨0, 31, 1, 31, 0⟩
      (by decide +kernel) (by decide +kernel)
    refine ⟨0, _, _, t, rt, fun hw => ⟨?_, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_isz _ hreg (by change reg ≠ 0; omega), hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide),
      csinc_cset_eq s cur.ready.el _ hZ]
    exact or_norm_eq_feIsZero a
  | 17, _ => -- add sp, sp, #48
    have hmem := hcode 17 (by decide) (by decide)
    have hnext := hcode 18 (by decide) (by decide)
    have hcont := isz_cont (i := 17) (by decide)
    have hnr := (isz_facts (i := 17) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hsp, hcal, hstk, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 48, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hsp' : t.regs.SP_EL0 = sp1 + 48#64 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
      change s.regs.SP_EL0 + 48#64 = sp1 + 48#64; rw [hsp]
    refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      hstk.carry hw,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
  | _ + 18, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
