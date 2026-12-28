/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNegWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static

/-! Binary-to-math functional correctness contract for `ct_fe_neg` (11w straight-line,
1 `bl` call to `ct_fe_sub`, 48B local stack frame `[sp1, sp1 + 48)`, 64B including callees). Joins generated
`CtFeNegWalk.walk_run` with `FE.Spec.{FeMemAt, feNeg}` via an abstract `ct_fe_sub` callee contract. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNeg
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNegWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem neg_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem neg_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt neg_checked hi

private theorem neg_op_plain {i : Nat} (hi : i < 10) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact ⟨rfl, rfl⟩
  | _ + 10, h => omega

private theorem neg_cont {i : Nat} (hi : i < 10) : Continues (words i) := by
  have f := neg_facts (Nat.lt_trans hi (by decide : 10 < count))
  have ⟨htls, hloc⟩ := neg_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem neg_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem neg_own_not_foot {sp1 q : BitVec 64}
    (h : ¬ InFoot (sp1 - 16#64) 64 q) : ¬ InFoot sp1 48 q := by
  have heq : sp1 - 16#64 + BitVec.ofNat 64 16 = sp1 := by bv_omega
  rw [← heq]
  exact CalleeFrame.disj_sub_window (by decide : 16 + 48 ≤ 64) h

private theorem neg_writeGuard16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {sp1 : BitVec 64} {k : Nat} (hk : k < 3)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hsp : s.regs.SP_EL0 = sp1) (hstk : CalleeFrame.StackBudget E s (sp1 - 16#64) 64) :
    WriteGuard s w 31#5 (sp1 + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
  have hacc := hown.w16 k (by omega)
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun _ => by rw [hsp]; simpa using hown.alignBits 0 (by decide), hacc.wr,
    hown.align16_at k, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hacc.low⟩

private theorem neg_disj_slot16 {sp1 : BitVec 64} (hlow : sp1.toNat + 48 ≤ 2 ^ 55)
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

/-- Callee-contract shape for `ct_fe_sub` at `subTarget` returning to `retPC` (with `SP = sp1`,
`x0 = rPtr`, `x1 = sp1` holding `Limbs4.zero`, `x2 = aPtr` holding canonical `a`, transitive
stack budget `[sp1 - 16, sp1 + 48)` = 16B callee + 48B own), stated as a genuine `Region.Contract`. -/
def SubZeroCalleeContract (E : Env) (subTarget retPC rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4) (s₀ : State) : Prop :=
  Contract E subTarget retPC
    (fun u =>
      u.regs.gpr[0] = rPtr ∧ u.regs.gpr[1] = sp1 ∧ u.regs.gpr[2] = aPtr ∧
      u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At u (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E u (sp1 - 16#64) 64 ∧
      FeReadAccess u aPtr ∧ FeReadAccess u rPtr ∧ FeWriteAccess E u rPtr ∧
      FeMemAt u sp1 Limbs4.zero ∧ FeMemAt u aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 16#64) 64 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t (sp1 - 16#64) 64 ∧
      FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧ FeMemAt t rPtr (feSub Limbs4.zero a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 16#64) 64 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

def NegState (E : Env) (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 + 48#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 2 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 16#64) 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 5 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 16#64) 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 6 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 16#64) 0#64 ∧ Word64At s (sp1 + 24#64) 0#64 ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 16#64) 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 7 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s sp1 Limbs4.zero ∧ FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 16#64) 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 8 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧ FeMemAt s rPtr (feSub Limbs4.zero a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 16#64) 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | 9 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧ FeMemAt s rPtr (feSub Limbs4.zero a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 16#64) 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.SP_EL0 = sp1 + 48#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 16#64) 64 ∧
      FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧ FeMemAt s rPtr (feNeg a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 16#64) 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)

private theorem setIfInBounds_ne_neg (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

private theorem feMemAt_frame_noWrite {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (hframe : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hlow : ptr.toNat + 32 ≤ 2 ^ 55) (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨word64At_frame_of_noWrite hframe (by omega) h.1,
   word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.1,
   word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.1,
   word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.2⟩

private theorem feMemAt_frame_pairPost {s t : State} {va ptr : BitVec 64} {x : Limbs4}
    {v : BitVec (pbytes2 64 * 8)}
    (r : PairPost s t va (pbytes2 64) v)
    (hlow : ptr.toNat + 32 ≤ 2 ^ 55)
    (hdisj : ∀ j < 32, ¬ InFoot va 16 (ptr + BitVec.ofNat 64 j))
    (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨word64At_frame_of_pairPost r (by omega) (fun j hj => hdisj j (by omega)) h.1,
   word64At_frame_of_pairPost r (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
     (fun j hj => by have := hdisj (8 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) h.2.1,
   word64At_frame_of_pairPost r (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
     (fun j hj => by have := hdisj (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) h.2.2.1,
   word64At_frame_of_pairPost r (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
     (fun j hj => by have := hdisj (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) h.2.2.2⟩

/-- Full binary-to-math `Region.Contract` for `ct_fe_neg` (entry `pcAt base 0` to `ret` at `pcAt base 10`). -/
theorem ct_fe_neg_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base subTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 7 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 7) subTarget blW blImm)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (_haCan : FeCanonical a)
    (hdisjA : ∀ j < 32, ¬ InFoot (sp1 - 16#64) 64 (aPtr + BitVec.ofNat 64 j))
    (hsub : SubZeroCalleeContract E subTarget (pcAt base 8) rPtr aPtr sp1 a s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => NegState E rPtr aPtr sp1 a s₀ s 0)
      (fun t => NegState E rPtr aPtr sp1 a s₀ t 10) := by
  refine walk_run E base (fun i s => NegState E rPtr aPtr sp1 a s₀ s i) ?_
  intro i hi
  have hi10 : i < 10 := by change i + 1 < 11 at hi; omega
  have hpc := neg_pcAt_succ base i
  match i, hi10 with
  | 0, _ => -- sub sp, sp, #48
    have hmem := hcode 0 (by decide) (by decide)
    have hnext := hcode 1 (by decide) (by decide)
    have hcont := neg_cont (i := 0) (by decide)
    have hnr := (neg_facts (i := 0) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := subSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 48, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hsp' : t.regs.SP_EL0 = sp1 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
      change s.regs.SP_EL0 - 48#64 = sp1
      rw [hsp]; bv_omega
    refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19], hstk.carry hw,
      haR.carry hw, hrR.carry hw, hrW.carry hw,
      feMemAt_frame_noWrite hframe haR.low ha,
      fun q hlo => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
  | 1, _ => -- mov x2, x1 (orr x2, xzr, x1)
    have hmem := hcode 1 (by decide) (by decide)
    have hnext := hcode 2 (by decide) (by decide)
    have hcont := neg_cont (i := 1) (by decide)
    have hnr := (neg_facts (i := 1) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 1, 0, 31, 2⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    refine ⟨2, _, _, t, rt, fun hw => ⟨by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx0],
      ?_, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_neg _ hreg (by change reg ≠ 2; omega), hcal reg hreg h19],
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_frame_noWrite hframe haR.low ha,
      fun q hlo => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold orrValue
    change (0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G 1 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< (0 : Nat))) = aPtr
    rw [BitVec.shiftLeft_zero, BitVec.zero_or]
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (1 : BitVec 5).toNat ≠ 31),
      Vector.getElem?_eq_getElem (by decide : (1 : BitVec 5).toNat < 31), Option.getD_some]
    rw [gprVec_projRegs_bv s 1 1 (by decide) rfl, hx1]
  | 2, _ => -- mov x1, sp (add x1, sp, #0)
    have hmem := hcode 2 (by decide) (by decide)
    have hnext := hcode 3 (by decide) (by decide)
    have hcont := neg_cont (i := 2) (by decide)
    have hnr := (neg_facts (i := 2) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx2, hsp, hcal, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 1, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    refine ⟨1, _, _, t, rt, fun hw => ⟨by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx0],
      ?_, by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx2],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 => by rw [rt.out.2.1, setIfInBounds_ne_neg _ hreg (by change reg ≠ 1; omega), hcal reg hreg h19],
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_frame_noWrite hframe haR.low ha,
      fun q hlo => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
    simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
    change s.regs.SP_EL0 + 0#64 = sp1
    rw [hsp, BitVec.add_zero]
  | 3, _ => -- stp x29, x30, [sp, #32]
    have hmem := hcode 3 (by decide) (by decide)
    have hnext := hcode 4 (by decide) (by decide)
    have hcont := neg_cont (i := 3) (by decide)
    have hnr := (neg_facts (i := 3) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hstk, haR, hrR, hrW, ha, hmem0⟩
    have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
    have hva : pairVa ⟨1, 4, 30, 31, 29⟩ s = sp1 + BitVec.ofNat 64 (16 * 2) := by
      change s.regs.SP_EL0 + 32#64 = sp1 + 32#64; rw [hsp]
    have hd1 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[29] := by
      change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
    have hd2 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
      change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
    rw [hva]
    refine ⟨neg_writeGuard16 (k := 2) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hown.inW q (inFoot_sub (by change 16 * 2 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    refine ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], by rw [rt.gpr, hx2], rt.sp.trans hsp,
      fun reg hreg h19 _ => by rw [rt.gpr, hcal reg hreg h19],
      by have hw0 := word64At_of_pairPost_lo rt; rw [hd1] at hw0; exact hw0,
      by have hw1 := word64At_of_pairPost_hi rt; rw [hd2] at hw1
         have h40 : sp1 + BitVec.ofNat 64 (16 * 2) + 8#64 = sp1 + 40#64 := by rw [BitVec.add_assoc]; rfl
         rw [h40] at hw1; exact hw1,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      feMemAt_frame_pairPost rt haR.low (fun j hj hinf => neg_own_not_foot (hdisjA j hj) (inFoot_sub (by omega) hinf)) ha,
      fun q hlo hnot => by
        rw [rt.frame q hlo.low (fun h => neg_own_not_foot hnot (inFoot_sub (by change 16 * 2 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo]⟩
  | 4, _ => -- add x29, sp, #32
    have hmem := hcode 4 (by decide) (by decide)
    have hnext := hcode 5 (by decide) (by decide)
    have hcont := neg_cont (i := 4) (by decide)
    have hnr := (neg_facts (i := 4) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 32, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hlow48 := (hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)).low
    refine ⟨29, _, _, t, rt, fun hw => ⟨by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx0],
      by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx1],
      by rw [rt.out.2.1, setIfInBounds_ne_neg _ (by omega) (by decide), hx2],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne_neg _ hreg (by change reg ≠ 29; omega), hcal reg hreg h19 h29],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_frame_noWrite hframe haR.low ha,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩⟩
  | 5, _ => -- stp xzr, xzr, [sp, #16]
    have hmem := hcode 5 (by decide) (by decide)
    have hnext := hcode 6 (by decide) (by decide)
    have hcont := neg_cont (i := 5) (by decide)
    have hnr := (neg_facts (i := 5) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 31, 31, 31⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, ha, hmem0⟩
    have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
    have hva : pairVa ⟨1, 2, 31, 31, 31⟩ s = sp1 + BitVec.ofNat 64 (16 * 1) := by
      change s.regs.SP_EL0 + 16#64 = sp1 + 16#64; rw [hsp]
    have hd0 : storeData 64 (⟨1, 2, 31, 31, 31⟩ : StpOffset.Fields).Rt s.regs = 0#64 := rfl
    have hd1 : storeData 64 (⟨1, 2, 31, 31, 31⟩ : StpOffset.Fields).Rt2 s.regs = 0#64 := rfl
    rw [hva]
    refine ⟨neg_writeGuard16 (k := 1) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hown.inW q (inFoot_sub (by change 16 * 1 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    have hlow48 := hown.low
    refine ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], by rw [rt.gpr, hx2], rt.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.gpr, hcal reg hreg h19 h29],
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (neg_disj_slot16 hlow48 (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hw29,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (neg_disj_slot16 hlow48 (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hw30,
      by have hw2 := word64At_of_pairPost_lo rt; rw [hd0] at hw2; exact hw2,
      by have hw3 := word64At_of_pairPost_hi rt; rw [hd1] at hw3
         have h24 : sp1 + BitVec.ofNat 64 (16 * 1) + 8#64 = sp1 + 24#64 := by rw [BitVec.add_assoc]; rfl
         rw [h24] at hw3; exact hw3,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      feMemAt_frame_pairPost rt haR.low (fun j hj hinf => neg_own_not_foot (hdisjA j hj) (inFoot_sub (by omega) hinf)) ha,
      fun q hlo hnot => by
        rw [rt.frame q hlo.low (fun h => neg_own_not_foot hnot (inFoot_sub (by change 16 * 1 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 6, _ => -- stp xzr, xzr, [sp, #0]
    have hmem := hcode 6 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := neg_cont (i := 6) (by decide)
    have hnr := (neg_facts (i := 6) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 31, 31, 31⟩
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hz2, hz3, hstk, haR, hrR, hrW, ha, hmem0⟩
    have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
    have hva : pairVa ⟨1, 0, 31, 31, 31⟩ s = sp1 + BitVec.ofNat 64 (16 * 0) := by
      change s.regs.SP_EL0 + 0#64 = sp1 + 0#64; rw [hsp]
    have hd0 : storeData 64 (⟨1, 0, 31, 31, 31⟩ : StpOffset.Fields).Rt s.regs = 0#64 := rfl
    have hd1 : storeData 64 (⟨1, 0, 31, 31, 31⟩ : StpOffset.Fields).Rt2 s.regs = 0#64 := rfl
    rw [hva]
    refine ⟨neg_writeGuard16 (k := 0) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hown.inW q (inFoot_sub (by change 16 * 0 + 16 ≤ 48; omega) hq), ?_⟩
    intro t rt hw
    have hlow48 := hown.low
    refine ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], by rw [rt.gpr, hx2], rt.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.gpr, hcal reg hreg h19 h29],
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (neg_disj_slot16 hlow48 (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hw29,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (neg_disj_slot16 hlow48 (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      ⟨by have hw0 := word64At_of_pairPost_lo rt; rw [hd0] at hw0
          have hz : sp1 + BitVec.ofNat 64 (16 * 0) = sp1 := BitVec.add_zero sp1
          rw [hz] at hw0; exact hw0,
       by have hw1 := word64At_of_pairPost_hi rt; rw [hd1] at hw1
          have hz : sp1 + BitVec.ofNat 64 (16 * 0) + 8#64 = sp1 + 8#64 := by rw [BitVec.add_zero]
          rw [hz] at hw1; exact hw1,
       word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (neg_disj_slot16 hlow48 (k₁ := 0) (k₂ := 1) (by decide) (by decide) (by decide) (sub := 0) (by decide)) hz2,
       word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (neg_disj_slot16 hlow48 (k₁ := 0) (k₂ := 1) (by decide) (by decide) (by decide) (sub := 8) (by decide)) hz3⟩,
      feMemAt_frame_pairPost rt haR.low (fun j hj hinf => neg_own_not_foot (hdisjA j hj) (inFoot_sub (by omega) hinf)) ha,
      fun q hlo hnot => by
        rw [rt.frame q hlo.low (fun h => neg_own_not_foot hnot (inFoot_sub (by change 16 * 0 + 16 ≤ 48; omega) h)),
            el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 7, _ => -- bl ct_fe_sub
    rw [← hpc]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (hpc ▸ hsub) (fun t ht => ht)
    intro s u hpcS ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, hzero, ha, hmem0⟩ ru hw _
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q :=
      fun q _ => ru.frame q
    have hlow48 := (hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)).low
    refine ⟨
      by rw [ru.gpr, Vector.getElem_set]; exact hx0,
      by rw [ru.gpr, Vector.getElem_set]; exact hx1,
      by rw [ru.gpr, Vector.getElem_set]; exact hx2,
      by rw [ru.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcS],
      ru.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hcal reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      feMemAt_frame_noWrite hframe (by omega) hzero,
      feMemAt_frame_noWrite hframe haR.low ha,
      fun q hlo _ hnot => by rw [ru.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 8, _ => -- ldp x29, x30, [sp, #32]
    have hmem := hcode 8 (by decide) (by decide)
    have hnext := hcode 9 (by decide) (by decide)
    have hcont := neg_cont (i := 8) (by decide)
    have hnr := (neg_facts (i := 8) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hsp, hcal, hw29, hw30, hstk, hrR, hrW, hr, hmem0⟩
    have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30],
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, fun _ => by rw [hsp]; simpa using hown.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 4, 30, 31, 29⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 4, 30, 31, 29⟩ = sp1 + 32#64 := by
        change s.regs.SP_EL0 + 32#64 = sp1 + 32#64; rw [hsp]
      rw [hbase]
      have hw30' : Word64At s (sp1 + 32#64 + 8#64) s₀.regs.gpr[30] := by simpa [BitVec.add_assoc] using hw30
      refine ldpView_of_word64At cur.sep hw29 hw30' ?_ (by have := hown.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      intro j hj
      have h1 := hown.normal (32 + j) (by omega)
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
    · intro t rt hw
      refine ⟨rt.sp.trans hsp, ?_, hstk.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_frame_noWrite rt.frame hrW.low hr,
        fun q hlo hnotR hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
      intro reg hreg h19
      by_cases h29 : reg < 29
      · rw [rt.gpr, setIfInBounds_ne_neg _ hreg (by change reg ≠ 30; omega),
            setIfInBounds_ne_neg _ hreg (by change reg ≠ 29; omega)]
        exact hcal reg hreg h19 h29
      · by_cases heq29 : reg = 29
        · subst heq29
          rw [rt.gpr, setIfInBounds_ne_neg _ (by omega) (by decide)]
          simp only [Vector.getElem_setIfInBounds]; rfl
        · have heq30 : reg = 30 := by omega
          subst heq30
          rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
  | 9, _ => -- add sp, sp, #48
    have hmem := hcode 9 (by decide) (by decide)
    have hnext := hcode 10 (by decide) (by decide)
    have hcont := neg_cont (i := 9) (by decide)
    have hnr := (neg_facts (i := 9) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hsp, hcal, hstk, hrR, hrW, hr, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 48, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hsp' : t.regs.SP_EL0 = sp1 + 48#64 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
      change s.regs.SP_EL0 + 48#64 = sp1 + 48#64
      rw [hsp]
    refine ⟨_, t, rt, fun hw => ⟨hsp', fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      hstk.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_frame_noWrite hframe hrW.low hr,
      fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
  | _ + 10, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
