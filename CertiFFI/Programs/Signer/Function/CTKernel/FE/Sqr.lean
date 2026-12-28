/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqrWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static

/-! Binary-to-math functional correctness contract for `ct_fe_sqr` (6w straight-line,
1 `bl` call to `ct_fe_mul`, 16B local stack frame `[sp1, sp1 + 16)`, 80B including callees). Joins generated
`CtFeSqrWalk.walk_run` with `FE.Spec.{FeMemAt, feSqr}` via an abstract `ct_fe_mul` callee contract. -/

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqr
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqrWalk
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

private theorem sqr_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem sqr_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt sqr_checked hi

private theorem sqr_op_plain {i : Nat} (hi : i < 5) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨rfl, rfl⟩
  | _ + 5, h => omega

private theorem sqr_cont {i : Nat} (hi : i < 5) : Continues (words i) := by
  have f := sqr_facts (Nat.lt_trans hi (by decide : 5 < count))
  have ⟨htls, hloc⟩ := sqr_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem sqr_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add16_stpPre_off (sp1 : BitVec 64) :
    sp1 + 16#64 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1 := by
  rw [BitVec.add_assoc]
  have hz : (16#64 : BitVec 64) + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem sqr_own_not_foot {sp1 q : BitVec 64}
    (h : ¬ InFoot (sp1 - 64#64) 80 q) : ¬ InFoot sp1 16 q := by
  have heq : sp1 - 64#64 + BitVec.ofNat 64 64 = sp1 := by bv_omega
  rw [← heq]
  exact CalleeFrame.disj_sub_window (by decide : 64 + 16 ≤ 80) h

/-- Callee-contract shape for `ct_fe_mul` at `mulTarget` returning to `retPC` (with `SP = sp1`,
transitive stack budget `[sp1 - 64, sp1 + 16)` = 64B callee + 16B own), stated as a genuine
`Region.Contract` from `mulTarget` to `retPC` (through `ret`). -/
def MulCalleeContract (E : Env) (mulTarget retPC rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4) (s₀ : State) : Prop :=
  Contract E mulTarget retPC
    (fun u =>
      u.regs.gpr[0] = rPtr ∧ u.regs.gpr[1] = aPtr ∧ u.regs.gpr[2] = aPtr ∧
      u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u sp1 s₀.regs.gpr[29] ∧ Word64At u (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E u (sp1 - 64#64) 80 ∧
      FeReadAccess u aPtr ∧ FeReadAccess u rPtr ∧ FeWriteAccess E u rPtr ∧
      FeMemAt u aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 64#64) 80 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t (sp1 - 64#64) 80 ∧
      FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧ FeMemAt t rPtr (feMul a a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 64#64) 80 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

def SqrState (E : Env) (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 + 16#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 64#64) 80 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 2 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 64#64) 80 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s aPtr ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 64#64) 80 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧ FeMemAt s rPtr (feMul a a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 64#64) 80 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.SP_EL0 = sp1 + 16#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 64#64) 80 ∧
      FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧ FeMemAt s rPtr (feSqr a) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 64#64) 80 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)

private theorem setIfInBounds_ne'' (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

/-- Full binary-to-math `Region.Contract` for `ct_fe_sqr` (entry `pcAt base 0` to `ret` at `pcAt base 5`). -/
theorem ct_fe_sqr_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base mulTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 3 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 3) mulTarget blW blImm)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (hdisjA : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 80 (aPtr + BitVec.ofNat 64 j))
    (hmul : MulCalleeContract E mulTarget (pcAt base 4) rPtr aPtr sp1 a s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => SqrState E rPtr aPtr sp1 a s₀ s 0)
      (fun t => SqrState E rPtr aPtr sp1 a s₀ t 5) := by
  refine walk_run E base (fun i s => SqrState E rPtr aPtr sp1 a s₀ s i) ?_
  intro i hi
  have hi5 : i < 5 := by change i + 1 < 6 at hi; omega
  have hpc := sqr_pcAt_succ base i
  match i, hi5 with
  | 0, _ => -- stp x29, x30, [sp, #-16]!
    have hmem := hcode 0 (by decide) (by decide)
    have hnext := hcode 1 (by decide) (by decide)
    have hcont := sqr_cont (i := 0) (by decide)
    have hnr := (sqr_facts (i := 0) (by decide)).nr
    refine step_stpPre_contract good hdet hmem hnext hcont hpc ⟨1, 126, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, haR, hrR, hrW, ha, hmem0⟩
    have hown := hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)
    have hpa : pairAddr s ⟨1, 126, 30, 31, 29⟩ = sp1 := by
      change s.regs.SP_EL0 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1
      rw [hsp, add16_stpPre_off]
    have hw0stk : StoreAccess s sp1 16 := by simpa using hown.w16 0 (by decide)
    refine ⟨⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, rfl, hnr,
      formAvoidsOkPL_append_left hcont.av, cur.bt, cur.small, cur.sep,
      by rw [hpa]; exact hw0stk.alias,
      by rw [hsp]; exact hown.alignBits 1 (by decide),
      by rw [hpa]; exact hw0stk.wr,
      by rw [hpa]; exact hown.alignBot,
      by rw [hpa]; exact hw0stk.low⟩,
      fun q hq => by rw [hpa] at hq; exact hown.inW q hq, ?_⟩
    intro t rt hw
    have haLow := haR.low
    refine ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], rt.sp.trans hpa,
      fun reg hreg h19 _ => by rw [rt.gpr, hcal reg hreg h19], ?_, ?_,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw, ?_, ?_⟩
    · have hw0 := word64At_of_stpPre_lo rt
      rw [hpa] at hw0
      have hd0 : storeData 64 (⟨1, 126, 30, 31, 29⟩ : StpPre.Fields).Rt s.regs = s₀.regs.gpr[29] := by
        change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
      rw [hd0] at hw0; exact hw0
    · have hw1 := word64At_of_stpPre_hi rt
      rw [hpa] at hw1
      have hd1 : storeData 64 (⟨1, 126, 30, 31, 29⟩ : StpPre.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
        change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
      rw [hd1] at hw1; exact hw1
    · refine ⟨word64At_frame_of_stpPre rt (by omega) (fun j hj => by rw [hpa]; exact sqr_own_not_foot (hdisjA j (by omega))) ha.1,
        word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun j hj => by rw [hpa]; have := sqr_own_not_foot (hdisjA (8 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) ha.2.1,
        word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun j hj => by rw [hpa]; have := sqr_own_not_foot (hdisjA (16 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) ha.2.2.1,
        word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun j hj => by rw [hpa]; have := sqr_own_not_foot (hdisjA (24 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) ha.2.2.2⟩
    · intro q hlo hnot
      rw [rt.frame q hlo.low (by rw [hpa]; exact sqr_own_not_foot hnot), el0ReadByte_seeReset, hmem0 q hlo]
  | 1, _ => -- mov x2, x1 (orr x2, xzr, x1)
    have hmem := hcode 1 (by decide) (by decide)
    have hnext := hcode 2 (by decide) (by decide)
    have hcont := sqr_cont (i := 1) (by decide)
    have hnr := (sqr_facts (i := 1) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 1, 0, 31, 2⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hlow16 := (hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)).low
    have haLow := haR.low
    refine ⟨2, _, _, t, rt, fun hw => ?_⟩
    refine ⟨by rw [rt.out.2.1, setIfInBounds_ne'' _ (by omega) (by decide), hx0],
      by rw [rt.out.2.1, setIfInBounds_ne'' _ (by omega) (by decide), hx1],
      ?_, rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne'' _ hreg (by change reg ≠ 2; omega), hcal reg hreg h19 h29],
      word64At_frame_of_noWrite hframe (by omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
    rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
    unfold orrValue
    change (0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G 1 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< (0 : Nat))) = aPtr
    rw [BitVec.shiftLeft_zero, BitVec.zero_or]
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (1 : BitVec 5).toNat ≠ 31),
      Vector.getElem?_eq_getElem (by decide : (1 : BitVec 5).toNat < 31), Option.getD_some]
    rw [gprVec_projRegs_bv s 1 1 (by decide) rfl, hx1]
  | 2, _ => -- mov x29, sp (add x29, sp, #0)
    have hmem := hcode 2 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := sqr_cont (i := 2) (by decide)
    have hnr := (sqr_facts (i := 2) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hlow16 := (hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)).low
    have haLow := haR.low
    refine ⟨29, _, _, t, rt, fun hw => ?_⟩
    refine ⟨by rw [rt.out.2.1, setIfInBounds_ne'' _ (by omega) (by decide), hx0],
      by rw [rt.out.2.1, setIfInBounds_ne'' _ (by omega) (by decide), hx1],
      by rw [rt.out.2.1, setIfInBounds_ne'' _ (by omega) (by decide), hx2],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h19 h29 => by rw [rt.out.2.1, setIfInBounds_ne'' _ hreg (by change reg ≠ 29; omega), hcal reg hreg h19 h29],
      word64At_frame_of_noWrite hframe (by omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo hnot => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 3, _ => -- bl ct_fe_mul
    rw [← hpc]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (hpc ▸ hmul) (fun t ht => ht)
    intro s u hpcS ⟨hx0, hx1, hx2, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, ha, hmem0⟩ ru hw _
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q :=
      fun q _ => ru.frame q
    have hlow16 := (hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)).low
    have haLow := haR.low
    refine ⟨
      by rw [ru.gpr, Vector.getElem_set]; exact hx0,
      by rw [ru.gpr, Vector.getElem_set]; exact hx1,
      by rw [ru.gpr, Vector.getElem_set]; exact hx2,
      by rw [ru.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcS],
      ru.sp.trans hsp,
      fun reg hreg h19 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hcal reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (by omega) hw29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30,
      hstk.carry hw, haR.carry hw, hrR.carry hw, hrW.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo _ hnot => by rw [ru.frame q, el0ReadByte_seeReset, hmem0 q hlo hnot]⟩
  | 4, _ => -- ldp x29, x30, [sp], #16
    have hmem := hcode 4 (by decide) (by decide)
    have hnext := hcode 5 (by decide) (by decide)
    have hcont := sqr_cont (i := 4) (by decide)
    have hnr := (sqr_facts (i := 4) (by decide)).nr
    refine step_ldpPost_contract good hdet hmem hnext hcont hpc ⟨1, 2, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hsp, hcal, hw29, hw30, hstk, hrR, hrW, hr, hmem0⟩
    have hown := hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)
    have hrLow := hrW.low
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30],
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl,
       by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.small,
       by rw [hsp]; simpa using hown.alignBits 0 (by decide),
       by rw [hsp]; exact ldpView_of_word64At cur.sep hw29 hw30 hown.normal hown.low⟩, ?_⟩
    intro t rt hw
    refine ⟨?_, ?_, hstk.carry hw, hrR.carry hw, hrW.carry hw, ?_, ?_⟩
    · rw [rt.sp, hsp]; rfl
    · intro reg hreg h19
      by_cases h29 : reg < 29
      · rw [rt.gpr, setIfInBounds_ne'' _ hreg (by change reg ≠ 30; omega), setIfInBounds_ne'' _ hreg (by change reg ≠ 29; omega)]
        exact hcal reg hreg h19 h29
      · by_cases heq29 : reg = 29
        · subst heq29
          rw [rt.gpr, setIfInBounds_ne'' _ (by omega) (by decide)]
          simp only [Vector.getElem_setIfInBounds]; rfl
        · have heq30 : reg = 30 := by omega
          subst heq30
          rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
    · exact ⟨word64At_frame_of_noWrite rt.frame (by omega) hr.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.2.2⟩
    · intro q hlo hnotR hnotS
      rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]
  | _ + 5, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
