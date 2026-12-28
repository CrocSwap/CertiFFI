/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqrNRegion
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
public import CertiFFI.Card.Walk.Cbz
public import CertiFFI.Card.Walk.BcondKept
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Subs

/-! Binary-to-math functional correctness contract for `ct_fe_sqr_n` (24w with 1 guarded loop,
1 `bl` call to `ct_fe_sqr` inside the loop, 64B local stack frame `[sp1, sp1 + 64)`, 144B including callees). Joins generated
`CtFeSqrNRegion.region_contract` with `FE.Spec.{FeMemAt, feSqrN, feSqrN_val}`. -/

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
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqrN
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSqrNRegion
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.Forms.Branch
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

private theorem sn_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem sn_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt sn_checked hi

private theorem sn_op_plain {i : Nat} (hi : i < 23) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _
  | 19, _ | 20, _ | 21, _ | 22, _ => exact ⟨rfl, rfl⟩
  | _ + 23, h => omega

private theorem sn_cont {i : Nat} (hi : i < 23) : Continues (words i) := by
  have f := sn_facts (Nat.lt_trans hi (by decide : 23 < count))
  have ⟨htls, hloc⟩ := sn_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem sn_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem setIfInBounds_ne_sn (g : Vector (BitVec 64) 31) {d i : Nat}
    (hi : i < 31) (hne : i ≠ d) (v : BitVec 64) :
    (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

theorem feSqr_feSqrN (a : Limbs4) (m : Nat) : feSqr (feSqrN a m) = feSqrN a (m + 1) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact ih (feSqr a)

/-- 8-byte-aligned output buffer access (`NormalLeaf` read + 16B pair write) for `ct_fe_sqr_n`. -/
structure SqrNOutAccess (E : Env) (s : State) (rPtr : BitVec 64) : Prop where
  r : FeReadAccess s rPtr
  w : FeWriteAccess E s rPtr

theorem SqrNOutAccess.carry {E : Env} {s t : State} {rPtr : BitVec 64}
    (h : SqrNOutAccess E s rPtr) (w : Walks (seeReset s) (seeReset t)) :
    SqrNOutAccess E t rPtr :=
  ⟨h.r.carry w, h.w.carry w⟩

private theorem sn_own_not_foot {sp1 q : BitVec 64}
    (h : ¬ InFoot (sp1 - 80#64) 144 q) : ¬ InFoot sp1 64 q := by
  have heq : sp1 - 80#64 + BitVec.ofNat 64 80 = sp1 := by bv_omega
  rw [← heq]
  exact CalleeFrame.disj_sub_window (by decide : 80 + 64 ≤ 144) h

private theorem sn_writeGuard16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {sp1 : BitVec 64} {k : Nat} (hk : k < 4)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hsp : s.regs.SP_EL0 = sp1) (hstk : CalleeFrame.StackBudget E s (sp1 - 80#64) 144) :
    WriteGuard s w 31#5 (sp1 + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hown := hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)
  have hacc := hown.w16 k (by omega)
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun _ => by rw [hsp]; simpa using hown.alignBits 0 (by decide), hacc.wr,
    hown.align16_at k, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hacc.low⟩

private theorem sn_writeHalfGuardOut16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {rPtr : BitVec 64} {k : Nat} (hk : k < 2)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hrW : SqrNOutAccess E s rPtr) :
    WriteHalfGuard s w 19#5 (rPtr + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hacc := hrW.w.w16 k hk
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun h => by simp at h, hacc.wr, ?_, isAligned8_add16 hrW.w.align k, hacc.low⟩
  intro i hi
  have hadd : rPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i =
      rPtr + BitVec.ofNat 64 (16 * k + i) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd]; exact hrW.r.normal (16 * k + i) (by change i < 16 at hi; omega)

private theorem sn_disj_slot {p : BitVec 64} {off1 off2 n2 m : Nat}
    (hlow : p.toNat + m ≤ 2 ^ 55) (h1 : off1 + 8 ≤ m) (h2 : off2 + n2 ≤ m)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + n2 ≤ off1) :
    ∀ j < 8, ¬ InFoot (p + BitVec.ofNat 64 off2) n2 (p + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have hL : (p + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR : (p + BitVec.ofNat 64 off2 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat hL hR heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

private theorem sn_not_inFoot_sub {p q : BitVec 64} {off n m : Nat}
    (hm : off + n ≤ m) (hq : ¬ InFoot p m q) : ¬ InFoot (p + BitVec.ofNat 64 off) n q :=
  fun h => hq (inFoot_sub hm h)

/-- Callee-contract shape for `ct_fe_sqr(sp1, sp1)` at `sqrTarget` returning to `retPC`
(with transitive stack budget `[sp1 - 80, sp1 + 64)` = 80B callee + 64B own), stated as
a genuine `Region.Contract` from `sqrTarget` to `retPC` (through `ret`). -/
def SqrInPlaceCalleeContract (E : Env) (sqrTarget retPC sp1 rPtr : BitVec 64)
    (s₀ : State) : Prop :=
  ∀ (curVal : Limbs4) (cnt : BitVec 64),
    Contract E sqrTarget retPC
      (fun u =>
        u.regs.gpr[0] = sp1 ∧ u.regs.gpr[1] = sp1 ∧ u.regs.gpr[19] = rPtr ∧ u.regs.gpr[20] = cnt ∧
        u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At u (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At u (sp1 + 40#64) s₀.regs.gpr[30] ∧
        Word64At u (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At u (sp1 + 56#64) s₀.regs.gpr[19] ∧
        CalleeFrame.StackBudget E u (sp1 - 80#64) 144 ∧ SqrNOutAccess E u rPtr ∧ FeMemAt u sp1 curVal ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q →
          el0ReadByte? u q = el0ReadByte? s₀ q))
      (fun t =>
        t.regs.gpr[19] = rPtr ∧ t.regs.gpr[20] = cnt ∧ t.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At t (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[30] ∧
        Word64At t (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At t (sp1 + 56#64) s₀.regs.gpr[19] ∧
        CalleeFrame.StackBudget E t (sp1 - 80#64) 144 ∧ SqrNOutAccess E t rPtr ∧ FeMemAt t sp1 (feSqr curVal) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q →
          el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Saved-frame bundle held throughout the loop body and epilogue of `ct_fe_sqr_n`. -/
structure SqrNFrame (E : Env) (rPtr sp1 : BitVec 64) (s₀ s : State) : Prop where
  x19 : s.regs.gpr[19] = rPtr
  sp : s.regs.SP_EL0 = sp1
  callee : ∀ reg (hr : reg < 31), 21 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]
  w29 : Word64At s (sp1 + 32#64) s₀.regs.gpr[29]
  w30 : Word64At s (sp1 + 40#64) s₀.regs.gpr[30]
  w20 : Word64At s (sp1 + 48#64) s₀.regs.gpr[20]
  w19 : Word64At s (sp1 + 56#64) s₀.regs.gpr[19]
  stk : CalleeFrame.StackBudget E s (sp1 - 80#64) 144
  rW : SqrNOutAccess E s rPtr
  memFrame : ∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q →
    el0ReadByte? s q = el0ReadByte? s₀ q

private theorem SqrNFrame.of_reg {E : Env} {rPtr sp1 : BitVec 64} {s₀ s t : State}
    {w : BitVec 32} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hf : SqrNFrame E rPtr sp1 s₀ s) (r : RegPost s t w d v fl)
    (hw : Walks (seeReset s) (seeReset t)) (hd19 : d ≠ 19) (hdC : d < 21 ∨ 29 ≤ d) :
    SqrNFrame E rPtr sp1 s₀ t where
  x19 := by rw [r.out.2.1, setIfInBounds_ne_sn _ (by omega) (by omega), hf.x19]
  sp := r.out.2.2.2.1.trans hf.sp
  callee := fun reg hreg h21 h29 => by
    rw [r.out.2.1, setIfInBounds_ne_sn _ hreg (by omega), hf.callee reg hreg h21 h29]
  w29 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29
  w30 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30
  w20 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20
  w19 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19
  stk := hf.stk.carry hw
  rW := hf.rW.carry hw
  memFrame := fun q hlo hnot => by rw [r.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnot]

private theorem SqrNFrame.of_noWrite {E : Env} {rPtr sp1 : BitVec 64} {s₀ s t : State}
    (hf : SqrNFrame E rPtr sp1 s₀ s)
    (hgpr : t.regs.gpr = s.regs.gpr) (hsp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hfr : ∀ q : BitVec 64, el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hw : Walks (seeReset s) (seeReset t)) : SqrNFrame E rPtr sp1 s₀ t where
  x19 := hgpr ▸ hf.x19
  sp := hsp.trans hf.sp
  callee := fun reg hreg h21 h29 => hgpr ▸ hf.callee reg hreg h21 h29
  w29 := word64At_frame_of_noWrite (fun q _ => hfr q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29
  w30 := word64At_frame_of_noWrite (fun q _ => hfr q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30
  w20 := word64At_frame_of_noWrite (fun q _ => hfr q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20
  w19 := word64At_frame_of_noWrite (fun q _ => hfr q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19
  stk := hf.stk.carry hw
  rW := hf.rW.carry hw
  memFrame := fun q hlo hnot => by rw [hfr q, el0ReadByte_seeReset, hf.memFrame q hlo hnot]

private theorem feMemAt_frame_of_noWrite {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hlow : ptr.toNat + 32 ≤ 2 ^ 55) (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨word64At_frame_of_noWrite hfr (by omega) h.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.1,
   word64At_frame_of_noWrite hfr (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.2⟩

/-- Prologue invariant for `ct_fe_sqr_n` across PCs `0..9`. -/
def SqrNFrontState (E : Env) (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (n : Nat) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧ s.regs.SP_EL0 = sp1 + 64#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ FeReadAccess s aPtr ∧ SqrNOutAccess E s rPtr ∧ FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ FeReadAccess s aPtr ∧ SqrNOutAccess E s rPtr ∧ FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 2 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ FeReadAccess s aPtr ∧ SqrNOutAccess E s rPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ FeReadAccess s aPtr ∧ SqrNOutAccess E s rPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.gpr[19] = rPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ FeReadAccess s aPtr ∧ SqrNOutAccess E s rPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 5 => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ SqrNFrame E rPtr sp1 s₀ s ∧
      FeReadAccess s aPtr ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 6 => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ SqrNFrame E rPtr sp1 s₀ s ∧
      FeReadAccess s aPtr ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 7 => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      SqrNFrame E rPtr sp1 s₀ s ∧ Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      FeReadAccess s aPtr ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 8 => s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      s.regs.gpr[8] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧
      SqrNFrame E rPtr sp1 s₀ s ∧ Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1
  | _ => s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
      SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 a

/-- Epilogue invariant for `ct_fe_sqr_n` across PCs `16..23` (indexed `0..7` relative to `16`). -/
def SqrNTailState (E : Env) (rPtr sp1 : BitVec 64) (res : Limbs4) (s₀ s : State) : Nat → Prop
  | 0 => SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 res
  | 1 => s.regs.gpr[8] = res.d0 ∧ s.regs.gpr[9] = res.d1 ∧
      SqrNFrame E rPtr sp1 s₀ s ∧ Word64At s (sp1 + 16#64) res.d2 ∧ Word64At s (sp1 + 24#64) res.d3
  | 2 => s.regs.gpr[8] = res.d0 ∧ s.regs.gpr[9] = res.d1 ∧
      s.regs.gpr[19] = rPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 16#64) res.d2 ∧ Word64At s (sp1 + 24#64) res.d3 ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[19] = rPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s rPtr res.d0 ∧ Word64At s (rPtr + 8#64) res.d1 ∧
      Word64At s (sp1 + 16#64) res.d2 ∧ Word64At s (sp1 + 24#64) res.d3 ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.gpr[8] = res.d2 ∧ s.regs.gpr[10] = res.d3 ∧
      s.regs.gpr[19] = rPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s rPtr res.d0 ∧ Word64At s (rPtr + 8#64) res.d1 ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 5 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 21 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeMemAt s rPtr res ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At s (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 6 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeMemAt s rPtr res ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.SP_EL0 = sp1 + 64#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      FeMemAt s rPtr res ∧
      CalleeFrame.StackBudget E s (sp1 - 80#64) 144 ∧ SqrNOutAccess E s rPtr ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot (sp1 - 80#64) 144 q → el0ReadByte? s q = el0ReadByte? s₀ q)

private theorem sn_cbz_target (base : BitVec 64) (s : State) (hpc : s.regs._PC = pcAt base 9) :
    Compare.target 7 s.regs = pcAt base 16 := by
  unfold Compare.target pcAt
  unfold pcAt at hpc
  rw [hpc, BitVec.add_assoc]; congr 1

/-- The signed word displacement of the loop back edge is encoded in B.cond bits 23–5. -/
private abbrev snBackImm : BitVec 19 := (words 15).extractLsb' 5 19

private theorem sn_bcond_target (base : BitVec 64) (s : State) (hpc : s.regs._PC = pcAt base 15) :
    Cond.target snBackImm s.regs = pcAt base 11 := by
  unfold Cond.target pcAt
  unfold pcAt at hpc
  rw [hpc, BitVec.add_assoc]; congr 1

private theorem sn_orr32_val (s : State) (n : Nat) (hn : n < 2 ^ 32)
    (h2 : s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n) :
    orrValue s ⟨0, 0, 2, 0, 31, 20⟩ = BitVec.ofNat 64 n := by
  unfold orrValue
  change BitVec.setWidth 64 ((IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))).extractLsb' 0 32 |||
    ((IsaWitness.Release.Export.KitL1.rd64G 2 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))).extractLsb' 0 32 <<< 0)) = BitVec.ofNat 64 n
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
    ite_eq_right (by decide : (2 : BitVec 5).toNat ≠ 31),
    Vector.getElem?_eq_getElem (by decide : (2 : BitVec 5).toNat < 31), Option.getD_some]
  rw [gprVec_projRegs_bv s 2 2 (by decide) rfl, h2]
  have hz : (0#64 : BitVec 64).extractLsb' 0 32 = 0#32 := rfl
  rw [hz, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem sn_awc_sub1_32 (m : Nat) (hm1 : 1 ≤ m) (hm : m < 2 ^ 32) :
    let rr := AddWithCarry (BitVec.ofNat 32 m) (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 1#32)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)
    rr.1 = BitVec.ofNat 32 (m - 1) ∧
    Sail.BitVec.extractLsb rr.2 2 2 = BitVec.ofBool (m == 1) := by
  dsimp only
  have h1 : (AddWithCarry (BitVec.ofNat 32 m) (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 1#32)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).1 = BitVec.ofNat 32 (m - 1) := by
    rw [IsaWitness.Release.Export.KitL1.awc_sub32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨h1, ?_⟩
  have hz : Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 m)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 1#32)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).2 2 2 =
      if IsZero (BitVec.ofNat 32 (m - 1)) then 1#1 else 0#1 := by
    rw [← h1]
    generalize BitVec.ofNat 32 m = a
    generalize IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 1#32 = b
    generalize IsaWitness.Forms.Impl.Forms.AddSubImm.cin true = c
    unfold AddWithCarry; dsimp only
    have hbit : ∀ (x y z w : BitVec 1), Sail.BitVec.extractLsb (x +++ y +++ z +++ w) 2 2 = y := by decide
    exact hbit _ _ _ _
  rw [hz]
  unfold IsZero
  by_cases hm1eq : m = 1
  · subst hm1eq; decide
  · have hne : BitVec.ofNat 32 (m - 1) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    change (if (BitVec.ofNat 32 (m - 1) == 0#32) = true then 1#1 else 0#1) = BitVec.ofBool (m == 1)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hm1eq]
    rfl

private theorem sn_subs32_val (s : State) (m : Nat) (hm1 : 1 ≤ m) (hm : m < 2 ^ 32)
    (h20 : s.regs.gpr[20] = BitVec.ofNat 64 m) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨0, 20, 20, 1, 0⟩ (projRegs s)).1 = BitVec.ofNat 64 (m - 1) ∧
    Sail.BitVec.extractLsb (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨0, 20, 20, 1, 0⟩ (projRegs s)).2 2 2 =
      BitVec.ofBool (m == 1) := by
  have h20' : BitVec.setWidth 32 (IsaWitness.Release.Export.KitL1.op64U 20 (projRegs s)) = BitVec.ofNat 32 m := by
    unfold IsaWitness.Release.Export.KitL1.op64U
    simp only [dite_eq_left (by decide : (20 : BitVec 5).toNat < 31), projRegs]
    change BitVec.setWidth 32 s.regs.gpr[20] = _
    rw [h20]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have himm : IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32 1 0 = 1#32 := rfl
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  dsimp only
  rw [ite_eq_right (by decide : ¬ ((0 : BitVec 1) = 1#1)), h20', himm]
  have ⟨h1, h2⟩ := sn_awc_sub1_32 m hm1 hm
  refine ⟨?_, h2⟩
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Loop body `11 → 15` (`add x0, sp, #0; add x1, sp, #0; bl ct_fe_sqr; subs w20, w20, #1`). -/
private theorem sn_loop_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 13 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 13) sqrTarget blW blImm)
    (rPtr sp1 : BitVec 64) (s₀ : State)
    (hsqr : SqrInPlaceCalleeContract E sqrTarget (pcAt base 14) sp1 rPtr s₀)
    (curVal : Limbs4) (m : Nat) (hm1 : 1 ≤ m) (hm : m < 2 ^ 32) :
    Contract E (pcAt base 11) (pcAt base 15)
      (fun s => s.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 curVal)
      (fun t => t.regs.gpr[20] = BitVec.ofNat 64 (m - 1) ∧ t.regs.PSTATE.Z = BitVec.ofBool (m == 1) ∧
        SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqr curVal)) := by
  -- Step 11: add x0, sp, #0
  have h11 : Contract E (pcAt base 11) (pcAt base 12)
      (fun s => s.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 curVal)
      (fun t => t.regs.gpr[0] = sp1 ∧ t.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 curVal) := by
    have hmem := hcode 11 (by decide) (by decide)
    have hnext := hcode 12 (by decide) (by decide)
    have hcont := sn_cont (i := 11) (by decide)
    have hnr := (sn_facts (i := 11) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont (sn_pcAt_succ base 11) ?_
    intro s _ cur ⟨h20, hf, hfe⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 0, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    refine ⟨0, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
         simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
         change s.regs.SP_EL0 + 0#64 = sp1; rw [hf.sp, BitVec.add_zero],
      by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), h20],
      hf.of_reg rt hw (by decide) (Or.inl (by decide)),
      feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩⟩
  -- Step 12: add x1, sp, #0
  have h12 : Contract E (pcAt base 12) (pcAt base 13)
      (fun s => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 curVal)
      (fun t => t.regs.gpr[0] = sp1 ∧ t.regs.gpr[1] = sp1 ∧ t.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 curVal) := by
    have hmem := hcode 12 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := sn_cont (i := 12) (by decide)
    have hnr := (sn_facts (i := 12) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont (sn_pcAt_succ base 12) ?_
    intro s _ cur ⟨h0, h20, hf, hfe⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 1, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    refine ⟨1, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), h0],
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
         simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
         change s.regs.SP_EL0 + 0#64 = sp1; rw [hf.sp, BitVec.add_zero],
      by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), h20],
      hf.of_reg rt hw (by decide) (Or.inl (by decide)),
      feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩⟩
  -- Step 13: bl ct_fe_sqr
  have h13 : Contract E (pcAt base 13) (pcAt base 14)
      (fun s => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[1] = sp1 ∧ s.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 curVal)
      (fun t => t.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqr curVal)) := by
    rw [← sn_pcAt_succ base 13]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (sn_pcAt_succ base 13 ▸ hsqr curVal (BitVec.ofNat 64 m)) ?_
    · intro s u hpcS ⟨h0, h1, h20, hf, hfe⟩ ru hw _
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
      have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨
        by rw [ru.gpr, Vector.getElem_set]; exact h0,
        by rw [ru.gpr, Vector.getElem_set]; exact h1,
        by rw [ru.gpr, Vector.getElem_set]; exact hf.x19,
        by rw [ru.gpr, Vector.getElem_set]; exact h20,
        by rw [ru.gpr, Vector.getElem_set_self, hpcS],
        ru.sp.trans hf.sp,
        fun reg hreg h21 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hf.callee reg hreg h21 h29,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
        hf.stk.carry hw, hf.rW.carry hw,
        feMemAt_frame_of_noWrite hframe (by omega) hfe,
        fun q hlo hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩
    · intro t ⟨hx19, h20, hsp, hcal, h29, h30, hw20, hw19, hstk, hrW, hfe, hmem⟩
      exact ⟨h20, ⟨hx19, hsp, hcal, h29, h30, hw20, hw19, hstk, hrW, hmem⟩, hfe⟩
  -- Step 14: subs w20, w20, #1
  have h14 : Contract E (pcAt base 14) (pcAt base 15)
      (fun s => s.regs.gpr[20] = BitVec.ofNat 64 m ∧ SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqr curVal))
      (fun t => t.regs.gpr[20] = BitVec.ofNat 64 (m - 1) ∧ t.regs.PSTATE.Z = BitVec.ofBool (m == 1) ∧
        SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqr curVal)) := by
    have hmem := hcode 14 (by decide) (by decide)
    have hnext := hcode 15 (by decide) (by decide)
    have hcont := sn_cont (i := 14) (by decide)
    have hnr := (sn_facts (i := 14) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont (sn_pcAt_succ base 14) ?_
    intro s _ cur ⟨h20, hf, hfe⟩
    obtain ⟨t, _, _, rt⟩ := subsImm cur.ready (cur.guard hcont hnr) ⟨0, 20, 20, 1, 0⟩
      (by decide +kernel) (by decide +kernel)
    have ⟨hv, hz⟩ := sn_subs32_val s m hm1 hm h20
    refine ⟨20, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hv],
      rt.out.2.2.1.2.1.trans hz,
      hf.of_reg rt hw (by decide) (Or.inl (by decide)),
      feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩⟩
  exact Contract.seq h11 (Contract.seq h12 (Contract.seq h13 h14))

/-- Full binary-to-math `Region.Contract` for `ct_fe_sqr_n` (entry `pcAt base 0` to `ret` at `pcAt base 23`). -/
theorem ct_fe_sqr_n_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base sqrTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 13 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 13) sqrTarget blW blImm)
    (hbaseLow : (base + entry).toNat + 4 * count ≤ 2 ^ 55)
    (rPtr aPtr sp1 : BitVec 64) (a : Limbs4) (n : Nat) (hn : n < 2 ^ 32) (s₀ : State)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 80#64) 144 (aPtr + BitVec.ofNat 64 j))
    (hdisjSR : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j))
    (hsqr : SqrInPlaceCalleeContract E sqrTarget (pcAt base 14) sp1 rPtr s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0)
      (fun t => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7) := by
  refine region_contract E base (n - 1)
    (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0)
    (fun t => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7)
    (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 9)
    (fun _ => n = 0)
    (fun s => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ s 0)
    (fun k s => n ≠ 0 ∧ k < n ∧ s.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧
      SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqrN a (n - 1 - k)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- hFront: 0 → 9
    refine contract_chain E (pcAt base) (fun i s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s i) 9 ?_
    intro i hi
    have hpc := sn_pcAt_succ base i
    match i, hi with
    | 0, _ => -- sub sp, sp, #64
      have hmem := hcode 0 (by decide) (by decide)
      have hnext := hcode 1 (by decide) (by decide)
      have hcont := sn_cont (i := 0) (by decide)
      have hnr := (sn_facts (i := 0) (by decide)).nr
      refine step_sp_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hstk, haR, hrW, ha, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := subSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 64, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hsp' : t.regs.SP_EL0 = sp1 := by
        rw [rt.sp]
        unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
        simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
        change s.regs.SP_EL0 - 64#64 = sp1; rw [hsp]; bv_omega
      refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], by rw [rt.gpr, hx2], hsp',
        fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
        hstk.carry hw, haR.carry hw, hrW.carry hw,
        feMemAt_frame_of_noWrite (fun q _ => rt.frame q) haR.low ha,
        fun q hlo _ => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
    | 1, _ => -- ldp x8, x9, [x1, #0]
      have hmem := hcode 1 (by decide) (by decide)
      have hnext := hcode 2 (by decide) (by decide)
      have hcont := sn_cont (i := 1) (by decide)
      have hnr := (sn_facts (i := 1) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 1, 8⟩ ?_
      intro s _ cur ⟨hx0, hx1, hx2, hsp, hcal, hstk, haR, hrW, ha, hmem0⟩
      refine ⟨a.d0, a.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 9, 1, 8⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 0, 9, 1, 8⟩ = aPtr := by
          change s.regs.gpr[1] + 0#64 = aPtr; rw [hx1, BitVec.add_zero]
        rw [hbase]
        exact ldpView_of_word64At cur.sep ha.1 ha.2.1
          (fun j hj => haR.normal j (by omega)) (by have := haR.low; omega)
      · intro t rt hw
        have haLow := haR.low
        refine ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx0],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx1],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx2],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
          by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
          rt.sp.trans hsp,
          fun reg hreg h19 => by rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 9; omega), setIfInBounds_ne_sn _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19],
          hstk.carry hw, haR.carry hw, hrW.carry hw,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2,
          fun q hlo hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
    | 2, _ => -- stp x20, x19, [sp, #48]
      have hmem := hcode 2 (by decide) (by decide)
      have hnext := hcode 3 (by decide) (by decide)
      have hcont := sn_cont (i := 2) (by decide)
      have hnr := (sn_facts (i := 2) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 6, 19, 31, 20⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx0, hx1, hx2, hx8, hx9, hsp, hcal, hstk, haR, hrW, ha2, ha3, hmem0⟩
      have hva : pairVa ⟨1, 6, 19, 31, 20⟩ s = sp1 + BitVec.ofNat 64 (16 * 3) := by
        change s.regs.SP_EL0 + 48#64 = _; rw [hsp]
      have hd0 : storeData 64 (⟨1, 6, 19, 31, 20⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[20] := by
        change s.regs.gpr[20] = _; exact hcal 20 (by decide) (by decide)
      have hd1 : storeData 64 (⟨1, 6, 19, 31, 20⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[19] := by
        change s.regs.gpr[19] = _; exact hcal 19 (by decide) (by decide)
      rw [hva]
      refine ⟨sn_writeGuard16 (k := 3) (by decide) cur hcont hnr hsp hstk,
        fun q hq => (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).inW q (inFoot_sub (off := 48) (m := 16) (n := 64) (by decide) hq), ?_⟩
      intro t rt hw
      have haLow := haR.low
      refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.gpr ▸ hx2, rt.gpr ▸ hx8, rt.gpr ▸ hx9, rt.sp.trans hsp,
        fun reg hreg h21 => by rw [rt.gpr]; exact hcal reg hreg (by omega),
        by rw [← hd0]; exact word64At_of_pairPost_lo rt,
        by rw [← hd1]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 3) + 8#64 = 56#64 by decide] using word64At_of_pairPost_hi rt,
        hstk.carry hw, haR.carry hw, hrW.carry hw,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 48) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (16 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 48) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (24 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3,
        fun q hlo hnotS => by
          rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 48) (n := 16) (m := 64) (by decide) (sn_own_not_foot hnotS)),
              el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
    | 3, _ => -- orr x19, xzr, x0
      have hmem := hcode 3 (by decide) (by decide)
      have hnext := hcode 4 (by decide) (by decide)
      have hcont := sn_cont (i := 3) (by decide)
      have hnr := (sn_facts (i := 3) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hx0, hx1, hx2, hx8, hx9, hsp, hcal, hw20, hw19, hstk, haR, hrW, ha2, ha3, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 0, 0, 31, 19⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have haLow := haR.low; have hsLow := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨19, _, _, t, rt, fun hw => ⟨
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx1],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx2],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx8],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx9],
        by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
           change (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) |||
                   (IsaWitness.Release.Export.KitL1.rd64G 0 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< 0)) = rPtr
           rw [BitVec.shiftLeft_zero]
           simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
             ite_eq_right (by decide : (0 : BitVec 5).toNat ≠ 31),
             Vector.getElem?_eq_getElem (by decide : (0 : BitVec 5).toNat < 31), Option.getD_some]
           rw [gprVec_projRegs_bv s 0 0 (by decide) rfl, hx0, BitVec.zero_or],
        rt.out.2.2.2.1.trans hsp,
        fun reg hreg h21 => by rw [rt.out.2.1, setIfInBounds_ne_sn _ hreg (by change reg ≠ 19; omega), hcal reg hreg h21],
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19,
        hstk.carry hw, haR.carry hw, hrW.carry hw,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3,
        fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
    | 4, _ => -- stp x29, x30, [sp, #32]
      have hmem := hcode 4 (by decide) (by decide)
      have hnext := hcode 5 (by decide) (by decide)
      have hcont := sn_cont (i := 4) (by decide)
      have hnr := (sn_facts (i := 4) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx1, hx2, hx8, hx9, hx19, hsp, hcal, hw20, hw19, hstk, haR, hrW, ha2, ha3, hmem0⟩
      have hva : pairVa ⟨1, 4, 30, 31, 29⟩ s = sp1 + BitVec.ofNat 64 (16 * 2) := by
        change s.regs.SP_EL0 + 32#64 = _; rw [hsp]
      have hd0 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[29] := by
        change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
      have hd1 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
        change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
      rw [hva]
      refine ⟨sn_writeGuard16 (k := 2) (by decide) cur hcont hnr hsp hstk,
        fun q hq => (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).inW q (inFoot_sub (off := 32) (m := 16) (n := 64) (by decide) hq), ?_⟩
      intro t rt hw
      have haLow := haR.low; have hsLow := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨rt.gpr ▸ hx1, rt.gpr ▸ hx2, rt.gpr ▸ hx8, rt.gpr ▸ hx9,
        ⟨rt.gpr ▸ hx19, rt.sp.trans hsp,
         fun reg hreg h21 _ => by rw [rt.gpr]; exact hcal reg hreg h21,
         by rw [← hd0]; exact word64At_of_pairPost_lo rt,
         by rw [← hd1]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 2) + 8#64 = 40#64 by decide] using word64At_of_pairPost_hi rt,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 48) (off2 := 32) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hw20,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 56) (off2 := 32) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hw19,
         hstk.carry hw, hrW.carry hw,
         fun q hlo hnotS => by
           rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) (sn_own_not_foot hnotS)),
               el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩,
        haR.carry hw,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (16 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (24 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3⟩
    | 5, _ => -- add x29, sp, #32
      have hmem := hcode 5 (by decide) (by decide)
      have hnext := hcode 6 (by decide) (by decide)
      have hcont := sn_cont (i := 5) (by decide)
      have hnr := (sn_facts (i := 5) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hx1, hx2, hx8, hx9, hf, haR, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 32, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
      have haLow := haR.low
      refine ⟨29, _, _, t, rt, fun hw => ⟨
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx1],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx2],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx8],
        by rw [rt.out.2.1, setIfInBounds_ne_sn _ (by omega) (by decide), hx9],
        hf.of_reg rt hw (by decide) (Or.inr (by decide)),
        haR.carry hw,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
        word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3⟩⟩
    | 6, _ => -- stp x8, x9, [sp, #0]
      have hmem := hcode 6 (by decide) (by decide)
      have hnext := hcode 7 (by decide) (by decide)
      have hcont := sn_cont (i := 6) (by decide)
      have hnr := (sn_facts (i := 6) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 31, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx1, hx2, hx8, hx9, hf, haR, ha2, ha3⟩
      have hva : pairVa ⟨1, 0, 9, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 0) := by
        change s.regs.SP_EL0 + 0#64 = _; rw [hf.sp]
      have hd0 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d0 := by
        change s.regs.gpr[8] = _; exact hx8
      have hd1 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d1 := by
        change s.regs.gpr[9] = _; exact hx9
      rw [hva]
      refine ⟨sn_writeGuard16 (k := 0) (by decide) cur hcont hnr hf.sp hf.stk,
        fun q hq => (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).inW q (inFoot_sub (off := 0) (m := 16) (n := 64) (by decide) hq), ?_⟩
      intro t rt hw
      have haLow := haR.low; have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨rt.gpr ▸ hx1, rt.gpr ▸ hx2,
        ⟨rt.gpr ▸ hf.x19, rt.sp.trans hf.sp,
         fun reg hreg h21 h29 => rt.gpr ▸ hf.callee reg hreg h21 h29,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 32) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w29,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 40) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w30,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 48) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w20,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 56) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w19,
         hf.stk.carry hw, hf.rW.carry hw,
         fun q hlo hnotS => by
           rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) (sn_own_not_foot hnotS)),
               el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩,
        by rw [← hd0]; simpa [BitVec.add_zero] using word64At_of_pairPost_lo rt,
        by rw [← hd1]; simpa [BitVec.add_zero] using word64At_of_pairPost_hi rt,
        haR.carry hw,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (16 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) (by
            have := sn_own_not_foot (hdisjAS (24 + j) (by omega)); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3⟩
    | 7, _ => -- ldp x8, x10, [x1, #16]
      have hmem := hcode 7 (by decide) (by decide)
      have hnext := hcode 8 (by decide) (by decide)
      have hcont := sn_cont (i := 7) (by decide)
      have hnr := (sn_facts (i := 7) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 1, 8⟩ ?_
      intro s _ cur ⟨hx1, hx2, hf, hd0, hd1, haR, ha2, ha3⟩
      refine ⟨a.d2, a.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 10, 1, 8⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 2, 10, 1, 8⟩ = aPtr + 16#64 := by
          change s.regs.gpr[1] + 16#64 = _; rw [hx1]
        rw [hbase]
        exact ldpView_of_word64At cur.sep ha2
          (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using ha3)
          (fun j hj => by
            have := haR.normal (16 + j) (by omega)
            simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
          (by have := haR.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · intro t rt hw
        have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
        refine ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx2],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
          by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
          ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hf.x19],
           rt.sp.trans hf.sp,
           fun reg hreg h21 h29 => by
             rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 10; omega),
                 setIfInBounds_ne_sn _ hreg (by change reg ≠ 8; omega), hf.callee reg hreg h21 h29],
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
           hf.stk.carry hw, hf.rW.carry hw,
           fun q hlo hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩,
          word64At_frame_of_noWrite rt.frame (by omega) hd0,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hd1⟩
    | 8, _ => -- stp x8, x10, [sp, #16]
      have hmem := hcode 8 (by decide) (by decide)
      have hnext := hcode 9 (by decide) (by decide)
      have hcont := sn_cont (i := 8) (by decide)
      have hnr := (sn_facts (i := 8) (by decide)).nr
      refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 31, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx2, hx8, hx10, hf, hd0, hd1⟩
      have hva : pairVa ⟨1, 2, 10, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 1) := by
        change s.regs.SP_EL0 + 16#64 = _; rw [hf.sp]
      have hd2 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d2 := by
        change s.regs.gpr[8] = _; exact hx8
      have hd3 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d3 := by
        change s.regs.gpr[10] = _; exact hx10
      rw [hva]
      refine ⟨sn_writeGuard16 (k := 1) (by decide) cur hcont hnr hf.sp hf.stk,
        fun q hq => (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).inW q (inFoot_sub (off := 16) (m := 16) (n := 64) (by decide) hq), ?_⟩
      intro t rt hw
      have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨rt.gpr ▸ hx2,
        ⟨rt.gpr ▸ hf.x19, rt.sp.trans hf.sp,
         fun reg hreg h21 h29 => rt.gpr ▸ hf.callee reg hreg h21 h29,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 32) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w29,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 40) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w30,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 48) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w20,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
           (sn_disj_slot hsLow (off1 := 56) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hf.w19,
         hf.stk.carry hw, hf.rW.carry hw,
         fun q hlo hnotS => by
           rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 16) (n := 16) (m := 64) (by decide) (sn_own_not_foot hnotS)),
               el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩,
        ⟨word64At_frame_of_pairPost rt (by omega)
          (by simpa [BitVec.add_zero] using sn_disj_slot hsLow (off1 := 0) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inl (by decide))) hd0,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (sn_disj_slot hsLow (off1 := 8) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inl (by decide))) hd1,
         by rw [← hd2]; exact word64At_of_pairPost_lo rt,
         by rw [← hd3]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 1) + 8#64 = 24#64 by decide] using word64At_of_pairPost_hi rt⟩⟩
    | _ + 9, h => omega
  · -- hSkip0: 9 → 16 (cbz w2, #28 taken when n = 0)
    refine Contract.ofSingle fun s hAt ⟨⟨hx2, hf, hfe⟩, hn0⟩ => ?_
    have hmem := hcode 9 (by decide) (by decide)
    have hnext := hcode 16 (by decide) (by decide)
    have hcont := sn_cont (i := 9) (by decide)
    have hnr := (sn_facts (i := 9) (by decide)).nr
    have cur := cursor_of_mem hdet hAt hmem
    have htgt := sn_cbz_target base s hAt.1
    have hlow16 : (pcAt base 16).toNat < 2 ^ 55 := by
      unfold pcAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcnt : count = 24 := rfl; rw [hcnt] at hbaseLow; omega
    obtain ⟨t, _, _, rt⟩ := cbz cur.ready (x := ⟨0, 7, 2⟩)
      ⟨by decide +kernel, by decide +kernel, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.sep,
       by dsimp only; rw [htgt]; exact hlow16⟩
    have hzero : IsZero (Compare.operand 0 (2 : BitVec 5).toNat s.regs) = true := by
      unfold IsZero Compare.operand
      change (s.regs.gpr[2].extractLsb' 0 32 == 0#32) = true
      rw [hx2, hn0]; rfl
    have hpc' : t.regs._PC = pcAt base 16 := by
      rw [rt.pc]; dsimp only; rw [hzero]; simp only [↓reduceIte, htgt]
    obtain ⟨hrun, hAt'⟩ := stepNoWrite good hmem hnext hAt.1 cur hcont rt.cycle hpc' rt.extra rt.vec (fun q _ => rt.frame q)
    refine ⟨t, hrun, hAt', hf.of_noWrite rt.gpr rt.sp rt.frame hrun.walk, ?_⟩
    rw [hn0]; exact feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe
  · -- hEnter0: 9 → 10 → 11 (cbz w2 fallthrough + orr w20, wzr, w2 when n ≠ 0)
    have h9 : Contract E (pcAt base 9) (pcAt base 10)
        (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 9 ∧ n ≠ 0)
        (fun t => n ≠ 0 ∧ t.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
          SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 a) := by
      refine Contract.ofSingle fun s hAt ⟨⟨hx2, hf, hfe⟩, hnz⟩ => ?_
      have hmem := hcode 9 (by decide) (by decide)
      have hnext := hcode 10 (by decide) (by decide)
      have hcont := sn_cont (i := 9) (by decide)
      have hnr := (sn_facts (i := 9) (by decide)).nr
      have cur := cursor_of_mem hdet hAt hmem
      have htgt := sn_cbz_target base s hAt.1
      have hlow16 : (pcAt base 16).toNat < 2 ^ 55 := by
        unfold pcAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hcnt : count = 24 := rfl; rw [hcnt] at hbaseLow; omega
      obtain ⟨t, _, _, rt⟩ := cbz cur.ready (x := ⟨0, 7, 2⟩)
        ⟨by decide +kernel, by decide +kernel, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.sep,
         by dsimp only; rw [htgt]; exact hlow16⟩
      have hzero : IsZero (Compare.operand 0 (2 : BitVec 5).toNat s.regs) = false := by
        unfold IsZero Compare.operand
        change (s.regs.gpr[2].extractLsb' 0 32 == 0#32) = false
        rw [hx2]
        apply beq_false_of_ne
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      have hpc' : t.regs._PC = pcAt base 10 := by
        rw [rt.pc]; dsimp only; rw [hzero]; simp only [Bool.false_eq_true, ↓reduceIte, hAt.1, sn_pcAt_succ base 9]
      obtain ⟨hrun, hAt'⟩ := stepNoWrite good hmem hnext hAt.1 cur hcont rt.cycle hpc' rt.extra rt.vec (fun q _ => rt.frame q)
      exact ⟨t, hrun, hAt', hnz, rt.gpr ▸ hx2, hf.of_noWrite rt.gpr rt.sp rt.frame hrun.walk,
        feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩
    have h10 : Contract E (pcAt base 10) (pcAt base 11)
        (fun s => n ≠ 0 ∧ s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧
          SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 a)
        (fun t => n ≠ 0 ∧ n - 1 < n ∧ t.regs.gpr[20] = BitVec.ofNat 64 (n - 1 + 1) ∧
          SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqrN a (n - 1 - (n - 1)))) := by
      have hmem := hcode 10 (by decide) (by decide)
      have hnext := hcode 11 (by decide) (by decide)
      have hcont := sn_cont (i := 10) (by decide)
      have hnr := (sn_facts (i := 10) (by decide)).nr
      refine step_reg_contract good hdet hmem hnext hcont (sn_pcAt_succ base 10) ?_
      intro s _ cur ⟨hnz, hx2, hf, hfe⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨0, 0, 2, 0, 31, 20⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hval := sn_orr32_val s n hn hx2
      refine ⟨20, _, _, t, rt, fun hw => ⟨hnz, by omega,
        by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hval, show n - 1 + 1 = n by omega],
        hf.of_reg rt hw (by decide) (Or.inl (by decide)),
        by rw [show n - 1 - (n - 1) = 0 by omega]
           exact feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩⟩
    exact Contract.seq h9 h10
  · -- hBack0: Inv0 (k + 1) → Inv0 k (loop body 11..14 + b.ne taken 15 → 11)
    intro k hk
    have hbody := sn_loop_body E good hdet base sqrTarget blW blImm hcode hbl rPtr sp1 s₀ hsqr
      (feSqrN a (n - 1 - (k + 1))) (k + 2) (by omega) (by omega)
    have hpre : Contract E (pcAt base 11) (pcAt base 15)
        (fun s => n ≠ 0 ∧ k + 1 < n ∧ s.regs.gpr[20] = BitVec.ofNat 64 (k + 1 + 1) ∧
          SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqrN a (n - 1 - (k + 1))))
        (fun t => t.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧ t.regs.PSTATE.Z = BitVec.ofBool (k + 2 == 1) ∧
          SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqr (feSqrN a (n - 1 - (k + 1))))) :=
      Contract.conseq (fun _ ⟨_, _, h20, hf, hfe⟩ => ⟨h20, hf, hfe⟩) hbody (fun _ h => h)
    have h15 : Contract E (pcAt base 15) (pcAt base 11)
        (fun s => s.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧ s.regs.PSTATE.Z = BitVec.ofBool (k + 2 == 1) ∧
          SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqr (feSqrN a (n - 1 - (k + 1)))))
        (fun t => n ≠ 0 ∧ k < n ∧ t.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧
          SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqrN a (n - 1 - k))) := by
      refine Contract.ofSingle fun s hAt ⟨h20, hZ, hf, hfe⟩ => ?_
      have hmem := hcode 15 (by decide) (by decide)
      have hnext := hcode 11 (by decide) (by decide)
      have hcont := sn_cont (i := 15) (by decide)
      have hnr := (sn_facts (i := 15) (by decide)).nr
      have cur := cursor_of_mem hdet hAt hmem
      have htgt := sn_bcond_target base s hAt.1
      have hlow11 : (pcAt base 11).toNat < 2 ^ 55 := by
        unfold pcAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hcnt : count = 24 := rfl; rw [hcnt] at hbaseLow; omega
      obtain ⟨t, _, _, rt⟩ := bcondKept cur.ready (x := ⟨snBackImm, 1⟩)
        ⟨by decide +kernel, by decide +kernel, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.sep,
         by dsimp only; rw [htgt]; exact hlow11⟩
      have hholds : IsaWitness.Forms.Impl.Forms.Conditional.holds 1 s.regs.PSTATE = true := by
        unfold IsaWitness.Forms.Impl.Forms.Conditional.holds
        have hZ0 : s.regs.PSTATE.Z = 0#1 := by rw [hZ]; simp
        rw [hZ0]; rfl
      have hpc' : t.regs._PC = pcAt base 11 := by
        rw [rt.pc]; dsimp only; rw [hholds]; simp only [↓reduceIte, htgt]
      obtain ⟨hrun, hAt'⟩ := stepNoWrite good hmem hnext hAt.1 cur hcont rt.cycle hpc' rt.extra rt.vec (fun q _ => rt.frame q)
      have heq : feSqr (feSqrN a (n - 1 - (k + 1))) = feSqrN a (n - 1 - k) := by
        rw [feSqr_feSqrN, show n - 1 - (k + 1) + 1 = n - 1 - k by omega]
      exact ⟨t, hrun, hAt', by omega, by omega, rt.gpr ▸ h20, hf.of_noWrite rt.gpr rt.sp rt.frame hrun.walk,
        heq ▸ feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩
    exact Contract.seq hpre h15
  · -- hExit0: Inv0 0 → Post0 (loop body 11..14 + b.ne fallthrough 15 → 16)
    have hbody := sn_loop_body E good hdet base sqrTarget blW blImm hcode hbl rPtr sp1 s₀ hsqr
      (feSqrN a (n - 1)) 1 (by decide) (by decide)
    have hpre : Contract E (pcAt base 11) (pcAt base 15)
        (fun s => n ≠ 0 ∧ 0 < n ∧ s.regs.gpr[20] = BitVec.ofNat 64 (0 + 1) ∧
          SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqrN a (n - 1 - 0)))
        (fun t => n ≠ 0 ∧ t.regs.PSTATE.Z = BitVec.ofBool (1 == 1) ∧
          SqrNFrame E rPtr sp1 s₀ t ∧ FeMemAt t sp1 (feSqr (feSqrN a (n - 1)))) := by
      intro s hAt ⟨hnz, _, h20, hf, hfe⟩
      obtain ⟨m, t, hrun, hAt', _, hZ, hf', hfe'⟩ := hbody s hAt ⟨h20, hf, hfe⟩
      exact ⟨m, t, hrun, hAt', hnz, hZ, hf', hfe'⟩
    have h15 : Contract E (pcAt base 15) (pcAt base 16)
        (fun s => n ≠ 0 ∧ s.regs.PSTATE.Z = BitVec.ofBool (1 == 1) ∧
          SqrNFrame E rPtr sp1 s₀ s ∧ FeMemAt s sp1 (feSqr (feSqrN a (n - 1))))
        (fun t => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 0) := by
      refine Contract.ofSingle fun s hAt ⟨hnz, hZ, hf, hfe⟩ => ?_
      have hmem := hcode 15 (by decide) (by decide)
      have hnext := hcode 16 (by decide) (by decide)
      have hcont := sn_cont (i := 15) (by decide)
      have hnr := (sn_facts (i := 15) (by decide)).nr
      have cur := cursor_of_mem hdet hAt hmem
      have htgt := sn_bcond_target base s hAt.1
      have hlow11 : (pcAt base 11).toNat < 2 ^ 55 := by
        unfold pcAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hcnt : count = 24 := rfl; rw [hcnt] at hbaseLow; omega
      obtain ⟨t, _, _, rt⟩ := bcondKept cur.ready (x := ⟨snBackImm, 1⟩)
        ⟨by decide +kernel, by decide +kernel, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.sep,
         by dsimp only; rw [htgt]; exact hlow11⟩
      have hholds : IsaWitness.Forms.Impl.Forms.Conditional.holds 1 s.regs.PSTATE = false := by
        unfold IsaWitness.Forms.Impl.Forms.Conditional.holds
        rw [hZ]; rfl
      have hpc' : t.regs._PC = pcAt base 16 := by
        rw [rt.pc]; dsimp only; rw [hholds]; simp only [Bool.false_eq_true, ↓reduceIte, hAt.1, sn_pcAt_succ base 15]
      obtain ⟨hrun, hAt'⟩ := stepNoWrite good hmem hnext hAt.1 cur hcont rt.cycle hpc' rt.extra rt.vec (fun q _ => rt.frame q)
      have heq : feSqr (feSqrN a (n - 1)) = feSqrN a n := by
        rw [feSqr_feSqrN, show n - 1 + 1 = n by omega]
      exact ⟨t, hrun, hAt', hf.of_noWrite rt.gpr rt.sp rt.frame hrun.walk,
        heq ▸ feMemAt_frame_of_noWrite (fun q _ => rt.frame q) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega) hfe⟩
    exact Contract.seq hpre h15
  · -- hTail: 16 → 23
    let res := feSqrN a n
    refine contract_chain E (fun j => pcAt base (16 + j)) (fun j s => SqrNTailState E rPtr sp1 res s₀ s j) 7 ?_
    intro j hj
    have hpc : pcAt base (16 + j) + 4#64 = pcAt base (16 + (j + 1)) := by
      rw [show 16 + (j + 1) = (16 + j) + 1 by omega]; exact sn_pcAt_succ base (16 + j)
    match j, hj with
    | 0, _ => -- 16: ldp x8, x9, [sp, #0]
      have hmem := hcode 16 (by decide) (by decide)
      have hnext := hcode 17 (by decide) (by decide)
      have hcont := sn_cont (i := 16) (by decide)
      have hnr := (sn_facts (i := 16) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 31, 8⟩ ?_
      intro s _ cur ⟨hf, hfe⟩
      refine ⟨res.d0, res.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        fun _ => by rw [hf.sp]; exact by simpa using (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).alignBits 0 (by decide), ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 9, 31, 8⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 0, 9, 31, 8⟩ = sp1 := by
          change s.regs.SP_EL0 + 0#64 = _; rw [hf.sp, BitVec.add_zero]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hfe.1 hfe.2.1
          (fun j hj => (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).normal j (by omega)) (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; omega)
      · intro t rt hw
        have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
        refine ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
          by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
          ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hf.x19],
           rt.sp.trans hf.sp,
           fun reg hreg h21 h29 => by
             rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 9; omega),
                 setIfInBounds_ne_sn _ hreg (by change reg ≠ 8; omega), hf.callee reg hreg h21 h29],
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w29,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w30,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
           word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
           hf.stk.carry hw, hf.rW.carry hw,
           fun q hlo hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.1,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.2⟩
    | 1, _ => -- 17: ldp x29, x30, [sp, #32]
      have hmem := hcode 17 (by decide) (by decide)
      have hnext := hcode 18 (by decide) (by decide)
      have hcont := sn_cont (i := 17) (by decide)
      have hnr := (sn_facts (i := 17) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩ ?_
      intro s _ cur ⟨hx8, hx9, hf, hd2, hd3⟩
      refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30], ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        fun _ => by rw [hf.sp]; exact by simpa using (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).alignBits 0 (by decide), ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 4, 30, 31, 29⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 4, 30, 31, 29⟩ = sp1 + 32#64 := by
          change s.regs.SP_EL0 + 32#64 = _; rw [hf.sp]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hf.w29
          (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using hf.w30)
          (fun j hj => by
            have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).normal (32 + j) (by omega)
            simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
          (by have := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · intro t rt hw
        have hsLow := (hf.stk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
        refine ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx8],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx9],
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hf.x19],
          rt.sp.trans hf.sp,
          fun reg hreg h21 => by
            by_cases h30 : reg = 30
            · subst h30; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
            · by_cases h29 : reg = 29
              · subst h29; rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
              · rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 30; omega),
                    setIfInBounds_ne_sn _ hreg (by change reg ≠ 29; omega)]
                exact hf.callee reg hreg h21 (by omega),
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hd2,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hd3,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w20,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf.w19,
          hf.stk.carry hw, hf.rW.carry hw,
          fun q hlo hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hf.memFrame q hlo hnotS]⟩
    | 2, _ => -- 18: stp x8, x9, [x19, #0]
      have hmem := hcode 18 (by decide) (by decide)
      have hnext := hcode 19 (by decide) (by decide)
      have hcont := sn_cont (i := 18) (by decide)
      have hnr := (sn_facts (i := 18) (by decide)).nr
      refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 19, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx8, hx9, hx19, hsp, hcal, hd2, hd3, hw20, hw19, hstk, hrW, hmem0⟩
      have hva : pairVa ⟨1, 0, 9, 19, 8⟩ s = rPtr + BitVec.ofNat 64 (16 * 0) := by
        change s.regs.gpr[19] + 0#64 = _; rw [hx19]
      have hdata0 : storeData 64 (⟨1, 0, 9, 19, 8⟩ : StpOffset.Fields).Rt s.regs = res.d0 := by
        change s.regs.gpr[8] = _; exact hx8
      have hdata1 : storeData 64 (⟨1, 0, 9, 19, 8⟩ : StpOffset.Fields).Rt2 s.regs = res.d1 := by
        change s.regs.gpr[9] = _; exact hx9
      rw [hva]
      refine ⟨sn_writeHalfGuardOut16 (k := 0) (by decide) cur hcont hnr hrW,
        fun q hq => hrW.w.inW q (inFoot_sub (off := 0) (m := 16) (n := 32) (by decide) hq), ?_⟩
      intro t rt hw
      have hsLow := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨rt.gpr ▸ hx19, rt.sp.trans hsp,
        fun reg hreg h21 => rt.gpr ▸ hcal reg hreg h21,
        by rw [← hdata0]; simpa [BitVec.add_zero] using word64At_of_pairPost_lo rt,
        by rw [← hdata1]; simpa [BitVec.add_zero] using word64At_of_pairPost_hi rt,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hd2,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hd3,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (48 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hw20,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (56 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hw19,
        hstk.carry hw, hrW.carry hw,
        fun q hlo hnotR hnotS => by
          rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) hnotR),
              el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
    | 3, _ => -- 19: ldp x8, x10, [sp, #16]
      have hmem := hcode 19 (by decide) (by decide)
      have hnext := hcode 20 (by decide) (by decide)
      have hcont := sn_cont (i := 19) (by decide)
      have hnr := (sn_facts (i := 19) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 31, 8⟩ ?_
      intro s _ cur ⟨hx19, hsp, hcal, hr0, hr1, hd2, hd3, hw20, hw19, hstk, hrW, hmem0⟩
      refine ⟨res.d2, res.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        fun _ => by rw [hsp]; exact by simpa using (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).alignBits 0 (by decide), ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 10, 31, 8⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 2, 10, 31, 8⟩ = sp1 + 16#64 := by
          change s.regs.SP_EL0 + 16#64 = _; rw [hsp]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hd2
          (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using hd3)
          (fun j hj => by
            have := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).normal (16 + j) (by omega)
            simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
          (by have := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · intro t rt hw
        have hrLow := hrW.w.low; have hsLow := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
        refine ⟨by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
          by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
          by rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide), setIfInBounds_ne_sn _ (by omega) (by decide), hx19],
          rt.sp.trans hsp,
          fun reg hreg h21 => by
            rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 10; omega),
                setIfInBounds_ne_sn _ hreg (by change reg ≠ 8; omega), hcal reg hreg h21],
          word64At_frame_of_noWrite rt.frame (by omega) hr0,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr1,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20,
          word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19,
          hstk.carry hw, hrW.carry hw,
          fun q hlo hnotR hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
    | 4, _ => -- 20: stp x8, x10, [x19, #16]
      have hmem := hcode 20 (by decide) (by decide)
      have hnext := hcode 21 (by decide) (by decide)
      have hcont := sn_cont (i := 20) (by decide)
      have hnr := (sn_facts (i := 20) (by decide)).nr
      refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 19, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
      intro s _ cur ⟨hx8, hx10, hx19, hsp, hcal, hr0, hr1, hw20, hw19, hstk, hrW, hmem0⟩
      have hva : pairVa ⟨1, 2, 10, 19, 8⟩ s = rPtr + BitVec.ofNat 64 (16 * 1) := by
        change s.regs.gpr[19] + 16#64 = _; rw [hx19]
      have hdata2 : storeData 64 (⟨1, 2, 10, 19, 8⟩ : StpOffset.Fields).Rt s.regs = res.d2 := by
        change s.regs.gpr[8] = _; exact hx8
      have hdata3 : storeData 64 (⟨1, 2, 10, 19, 8⟩ : StpOffset.Fields).Rt2 s.regs = res.d3 := by
        change s.regs.gpr[10] = _; exact hx10
      rw [hva]
      refine ⟨sn_writeHalfGuardOut16 (k := 1) (by decide) cur hcont hnr hrW,
        fun q hq => hrW.w.inW q (inFoot_sub (off := 16) (m := 16) (n := 32) (by decide) hq), ?_⟩
      intro t rt hw
      have hrLow := hrW.w.low; have hsLow := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low
      refine ⟨rt.sp.trans hsp,
        fun reg hreg h21 => rt.gpr ▸ hcal reg hreg h21,
        ⟨word64At_frame_of_pairPost rt (by omega)
          (by simpa [BitVec.add_zero] using sn_disj_slot hrLow (off1 := 0) (off2 := 16) (n2 := 16) (m := 32) (by decide) (by decide) (Or.inl (by decide))) hr0,
         word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (sn_disj_slot hrLow (off1 := 8) (off2 := 16) (n2 := 16) (m := 32) (by decide) (by decide) (Or.inl (by decide))) hr1,
         by rw [← hdata2]; exact word64At_of_pairPost_lo rt,
         by rw [← hdata3]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 1) + 8#64 = 24#64 by decide] using word64At_of_pairPost_hi rt⟩,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 16) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (48 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hw20,
        word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (fun j hj => sn_not_inFoot_sub (off := 16) (n := 16) (m := 32) (by decide) (by
            have := hdisjSR (56 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hw19,
        hstk.carry hw, hrW.carry hw,
        fun q hlo hnotR hnotS => by
          rw [rt.frame q hlo.low (sn_not_inFoot_sub (off := 16) (n := 16) (m := 32) (by decide) hnotR),
              el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
    | 5, _ => -- 21: ldp x20, x19, [sp, #48]
      have hmem := hcode 21 (by decide) (by decide)
      have hnext := hcode 22 (by decide) (by decide)
      have hcont := sn_cont (i := 21) (by decide)
      have hnr := (sn_facts (i := 21) (by decide)).nr
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 6, 19, 31, 20⟩ ?_
      intro s _ cur ⟨hsp, hcal, hfe, hw20, hw19, hstk, hrW, hmem0⟩
      refine ⟨s₀.regs.gpr[20], s₀.regs.gpr[19], ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        fun _ => by rw [hsp]; exact by simpa using (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).alignBits 0 (by decide), ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 6, 19, 31, 20⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 6, 19, 31, 20⟩ = sp1 + 48#64 := by
          change s.regs.SP_EL0 + 48#64 = _; rw [hsp]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hw20
          (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using hw19)
          (fun j hj => by
            have := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).normal (48 + j) (by omega)
            simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
          (by have := (hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)).low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · intro t rt hw
        refine ⟨rt.sp.trans hsp,
          fun reg hreg h19 => by
            by_cases h19eq : reg = 19
            · subst h19eq; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
            · by_cases h20eq : reg = 20
              · subst h20eq; rw [rt.gpr, setIfInBounds_ne_sn _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
              · rw [rt.gpr, setIfInBounds_ne_sn _ hreg (by change reg ≠ 19; omega),
                    setIfInBounds_ne_sn _ hreg (by change reg ≠ 20; omega)]
                exact hcal reg hreg (by omega),
          feMemAt_frame_of_noWrite rt.frame hrW.w.low hfe,
          hstk.carry hw, hrW.carry hw,
          fun q hlo hnotR hnotS => by rw [rt.frame q hlo.low, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
    | 6, _ => -- 22: add sp, sp, #64
      have hmem := hcode 22 (by decide) (by decide)
      have hnext := hcode 23 (by decide) (by decide)
      have hcont := sn_cont (i := 22) (by decide)
      have hnr := (sn_facts (i := 22) (by decide)).nr
      refine step_sp_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hsp, hcal, hfe, hstk, hrW, hmem0⟩
      obtain ⟨t, _, _, rt⟩ := addSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 64, 0⟩
        (by decide) (by decide +kernel) (by decide +kernel)
      have hsp' : t.regs.SP_EL0 = sp1 + 64#64 := by
        rw [rt.sp]
        unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
        simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
        change s.regs.SP_EL0 + 64#64 = sp1 + 64#64; rw [hsp]
      refine ⟨_, t, rt, fun hw => ⟨hsp',
        fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
        feMemAt_frame_of_noWrite (fun q _ => rt.frame q) hrW.w.low hfe,
        hstk.carry hw, hrW.carry hw,
        fun q hlo hnotR hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩⟩
    | _ + 7, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
