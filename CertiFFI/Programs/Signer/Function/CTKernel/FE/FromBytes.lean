/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ClangBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeFromBytesWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
public import CertiFFI.Card.Walk.ExtrRev

/-! Binary-to-math functional correctness contract for `ct_fe_from_bytes` (17w straight-line,
1 `bl` call to `ct_fe_norm`, 16B stack frame `[sp1, sp1 + 16)`). Joins generated
`CtFeFromBytesWalk.walk_run` with `FE.ClangBridge.rev64_eq_be64OfBytes` and
`FE.Spec.{Bytes32MemAt, FeMemAt, feFromBytes}`. -/

open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot TagEq)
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
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeFromBytes
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeFromBytesWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 loadVal storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

private theorem fb_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem fb_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt fb_checked hi

private theorem fb_op_plain {i : Nat} (hi : i < 16) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => exact ⟨rfl, rfl⟩
  | _ + 16, h => omega

private theorem fb_cont {i : Nat} (hi : i < 16) : Continues (words i) := by
  have f := fb_facts (Nat.lt_trans hi (by decide : 16 < count))
  have ⟨htls, hloc⟩ := fb_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem fb_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Pack 8 consecutive bytes starting at `off` into a 64-bit LE word. -/
def le64OfBytes (b : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  BitVec.setWidth 64 (b off) |||
  (BitVec.setWidth 64 (b (off + 1)) <<< 8) |||
  (BitVec.setWidth 64 (b (off + 2)) <<< 16) |||
  (BitVec.setWidth 64 (b (off + 3)) <<< 24) |||
  (BitVec.setWidth 64 (b (off + 4)) <<< 32) |||
  (BitVec.setWidth 64 (b (off + 5)) <<< 40) |||
  (BitVec.setWidth 64 (b (off + 6)) <<< 48) |||
  (BitVec.setWidth 64 (b (off + 7)) <<< 56)

theorem le64OfBytes_extract (b : Nat → BitVec 8) (off : Nat) {j : Nat} (hj : j < 8) :
    (le64OfBytes b off).extractLsb' (8 * j) 8 = b (off + j) := by
  unfold le64OfBytes
  apply BitVec.eq_of_getElem_eq
  intro k hk
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
    | _ + 8, h => omega
  | _ + 8, h => omega

theorem word64At_of_bytes32At {s : State} {bPtr : BitVec 64} {b : Nat → BitVec 8}
    (hb : Bytes32MemAt s bPtr b) {k : Nat} (hk : k < 4) :
    Word64At s (bPtr + BitVec.ofNat 64 (8 * k)) (le64OfBytes b (8 * k)) := by
  intro j hj
  rw [le64OfBytes_extract b (8 * k) hj]
  have h1 := hb (8 * k + j) (by omega)
  simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1

private def revLanes64 (v : BitVec 64) : BitVec 64 :=
  [(0, 56), (8, 48), (16, 40), (24, 32), (32, 24), (40, 16), (48, 8), (56, 0)].foldl
    (fun dst (lane : Nat × Nat) =>
      Sail.BitVec.updateSubrange' dst lane.2 8 (v.extractLsb' lane.1 8)) 0#64

private theorem revLanes64_eq (v : BitVec 64) : revLanes64 v = rev64 v := by
  simp only [revLanes64, List.foldl, Sail.BitVec.updateSubrange']
  unfold rev64
  apply BitVec.eq_of_getElem_eq; intro k hk
  have hq : k / 8 < 8 := by omega
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hkeq : k = 8 * (k / 8) + k % 8 := by omega
  revert hk
  rw [hkeq]
  generalize k / 8 = q at hq ⊢
  generalize k % 8 = r at hr ⊢
  intro hk
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
    | _ + 8, h => omega
  | _ + 8, h => omega

/-- Evaluate REV X at the exported register interface by reducing its eight byte lanes. -/
theorem rev64_eq_byteSwapX64 (rn : BitVec 5) (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.Forms.Reversal.Byte.value .X64 rn (IsaWitness.Release.Export.KitL1.onGpr g) =
      rev64 (IsaWitness.Release.Export.KitL1.rd64G rn g) :=
  revLanes64_eq (IsaWitness.Release.Export.KitL1.rd64G rn g)

private theorem setIfInBounds_ne_fb (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

private theorem fb_loadView {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {bPtr v : BitVec 64} {k : Nat} (hk : k < 4)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hx1 : s.regs.gpr[1] = bPtr) (hbRead : FeReadAccess s bPtr)
    (hword : Word64At s (bPtr + BitVec.ofNat 64 (8 * k)) v) :
    LoadView s w LdrImmU.form.seeIndex 64 1#5 (BitVec.ofNat 64 (8 * k)) v := by
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal 1#5 s.regs + BitVec.ofNat 64 (8 * k) =
      bPtr + BitVec.ofNat 64 (8 * k) := by
    change s.regs.gpr[1] + BitVec.ofNat 64 (8 * k) = _; rw [hx1]
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by intro h; simp at h, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_, ?_, ?_⟩
  · rintro u ⟨f, draw, reach⟩
    obtain ⟨_, _, _, B⟩ := cur.ready.start
    exact site_bti IsaWitness.Export.S4.s4_fetchInstr LdrImmU.form.seeIndex B.H reach cur.bt
  · intro i hi; rw [hbase, el0ReadByte_seeReset]; exact hword i hi
  · intro i hi; rw [hbase]; change i < 8 at hi
    have h1 := hbRead.normal (8 * k + i) (by omega)
    simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
  · rw [hbase]; change (bPtr + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 55
    have hlow := hbRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [hbase]; exact isAligned_add8 hbRead.align k

private theorem fb_writeGuard {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {rPtr : BitVec 64} {k : Nat} (hk : k < 4)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hrWrite : FeWrite8Access E s rPtr) :
    WriteGuard s w 0#5 (rPtr + BitVec.ofNat 64 (8 * k)) 8 := by
  have hacc := hrWrite.w8 k hk
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, by intro h; simp at h, hacc.wr, isAligned_add8 hrWrite.align k,
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), hacc.low⟩

private theorem fb_disj_r_sp {rPtr sp1 : BitVec 64}
    (hdisjRS : ∀ j < 32, ¬ InFoot sp1 16 (rPtr + BitVec.ofNat 64 j))
    (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55) (hspLow : sp1.toNat + 16 ≤ 2 ^ 55)
    {k : Nat} (hk : k < 4) {sub : Nat} (hsub : sub ≤ 8) :
    ∀ j < 8, ¬ InFoot (rPtr + BitVec.ofNat 64 (8 * k)) 8
      (sp1 + BitVec.ofNat 64 sub + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have ha : (sp1 + BitVec.ofNat 64 sub + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : (rPtr + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat ha hb heq
  have h1 := hdisjRS (8 * k + i) (by omega)
  apply h1
  refine ⟨sub + j, by omega, ?_⟩
  unfold TagEq
  rw [untag_eq_self_of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      untag_eq_self_of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat ⊢
  omega

private theorem fb_disj_r_b {rPtr bPtr : BitVec 64}
    (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55) (hbLow : bPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjRB : Disjoint32 rPtr bPtr) {k₁ k₂ : Nat} (hk₁ : k₁ < 4) (hk₂ : k₂ < 4) :
    ∀ j < 8, ¬ InFoot (rPtr + BitVec.ofNat 64 (8 * k₁)) 8
      (bPtr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have ha : (bPtr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : (rPtr + BitVec.ofNat 64 (8 * k₁) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat ha hb heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rcases hdisjRB with h | h <;> omega

private theorem add16_stpPre_fb (sp1 : BitVec 64) :
    sp1 + 16#64 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1 := by
  rw [BitVec.add_assoc]
  have hz : (16#64 : BitVec 64) + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = 0#64 := by decide
  rw [hz, BitVec.add_zero]

/-- Callee-contract shape for `ct_fe_norm` at `normTarget` returning to `retPC` (with `x0 = rPtr`, `SP = sp1`),
stated as a genuine `Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def NormOnRCalleeContract (E : Env) (normTarget retPC rPtr sp1 : BitVec 64)
    (x : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun u =>
      u.regs.gpr[0] = rPtr ∧ u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u sp1 s₀.regs.gpr[29] ∧ Word64At u (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E u sp1 16 ∧ FeReadAccess u rPtr ∧ FeWriteAccess E u rPtr ∧
      FeMemAt u rPtr x ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t sp1 16 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
      FeMemAt t rPtr (feNorm x) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Persistent base across steps `1..13` of `ct_fe_from_bytes`. -/
structure FbMidBase (E : Env) (rPtr bPtr sp1 : BitVec 64) (s₀ s : State) : Prop where
  x0 : s.regs.gpr[0] = rPtr
  x1 : s.regs.gpr[1] = bPtr
  sp : s.regs.SP_EL0 = sp1
  callee : ∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]
  w29 : Word64At s sp1 s₀.regs.gpr[29]
  w30 : Word64At s (sp1 + 8#64) s₀.regs.gpr[30]
  stk : CalleeFrame.StackBudget E s sp1 16
  bRead : FeReadAccess s bPtr
  rRead : FeReadAccess s rPtr
  rWrite : FeWrite8Access E s rPtr
  memFrame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
    el0ReadByte? s q = el0ReadByte? s₀ q

private theorem FbMidBase.of_reg {E : Env} {rPtr bPtr sp1 : BitVec 64} {s₀ s t : State}
    {w : BitVec 32} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hb : FbMidBase E rPtr bPtr sp1 s₀ s) (r : RegPost s t w d v fl)
    (hw : Walks (seeReset s) (seeReset t)) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdC : d < 19 ∨ d = 29) :
    FbMidBase E rPtr bPtr sp1 s₀ t where
  x0 := by rw [r.out.2.1, setIfInBounds_ne_fb _ (by omega) (by omega), hb.x0]
  x1 := by rw [r.out.2.1, setIfInBounds_ne_fb _ (by omega) (by omega), hb.x1]
  sp := r.out.2.2.2.1.trans hb.sp
  callee := fun reg hreg h19 h29 => by
    rw [r.out.2.1, setIfInBounds_ne_fb _ hreg (by omega), hb.callee reg hreg h19 h29]
  w29 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hb.stk.low; omega) hb.w29
  w30 := word64At_frame_of_noWrite (fun q _ => r.frame q) (by have := hb.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb.w30
  stk := hb.stk.carry hw
  bRead := hb.bRead.carry hw
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnotR hnotS => by
    rw [r.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnotR hnotS]

private theorem FbMidBase.of_ldr {E : Env} {rPtr bPtr sp1 : BitVec 64} {s₀ s t : State}
    {rt : BitVec 5} {v : BitVec 64}
    (hb : FbMidBase E rPtr bPtr sp1 s₀ s) (r : LoadPost s t rt v)
    (hw : Walks (seeReset s) (seeReset t)) (ht0 : rt.toNat ≠ 0) (ht1 : rt.toNat ≠ 1) (htC : rt.toNat < 19) :
    FbMidBase E rPtr bPtr sp1 s₀ t where
  x0 := by rw [r.gpr, setIfInBounds_ne_fb _ (by omega) (by omega), hb.x0]
  x1 := by rw [r.gpr, setIfInBounds_ne_fb _ (by omega) (by omega), hb.x1]
  sp := r.kept.1.1.trans hb.sp
  callee := fun reg hreg h19 h29 => by
    rw [r.gpr, setIfInBounds_ne_fb _ hreg (by omega), hb.callee reg hreg h19 h29]
  w29 := word64At_frame_of_noWrite r.frame (by have := hb.stk.low; omega) hb.w29
  w30 := word64At_frame_of_noWrite r.frame (by have := hb.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb.w30
  stk := hb.stk.carry hw
  bRead := hb.bRead.carry hw
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnotR hnotS => by
    rw [r.frame q hlo, el0ReadByte_seeReset, hb.memFrame q hlo hnotR hnotS]

private theorem FbMidBase.of_str {E : Env} {rPtr bPtr sp1 : BitVec 64} {s₀ s t : State}
    {k : Nat} (hk : k < 4) {v : BitVec 64}
    (hb : FbMidBase E rPtr bPtr sp1 s₀ s)
    (hdisjRS : ∀ j < 32, ¬ InFoot sp1 16 (rPtr + BitVec.ofNat 64 j))
    (r : WritePost s t (rPtr + BitVec.ofNat 64 (8 * k)) 8 v)
    (hw : Walks (seeReset s) (seeReset t)) :
    FbMidBase E rPtr bPtr sp1 s₀ t where
  x0 := by rw [r.gpr, hb.x0]
  x1 := by rw [r.gpr, hb.x1]
  sp := r.kept.1.1.trans hb.sp
  callee := fun reg hreg h19 h29 => by rw [r.gpr, hb.callee reg hreg h19 h29]
  w29 := word64At_frame_of_writePost r (by have := hb.stk.low; omega)
    (by simpa [BitVec.add_zero] using fb_disj_r_sp hdisjRS hb.rWrite.low hb.stk.low hk (sub := 0) (by decide)) hb.w29
  w30 := word64At_frame_of_writePost r (by have := hb.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (fb_disj_r_sp hdisjRS hb.rWrite.low hb.stk.low hk (sub := 8) (by decide)) hb.w30
  stk := hb.stk.carry hw
  bRead := hb.bRead.carry hw
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnotR hnotS => by
    rw [r.frame q hlo (fun h => hnotR (inFoot_sub (by omega) h)),
        el0ReadByte_seeReset, hb.memFrame q hlo hnotR hnotS]

def FromBytesState (E : Env) (rPtr bPtr sp1 : BitVec 64) (b : Nat → BitVec 8) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = bPtr ∧ s.regs.SP_EL0 = sp1 + 16#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 16 ∧ FeReadAccess s bPtr ∧ FeReadAccess s rPtr ∧ FeWrite8Access E s rPtr ∧
      Bytes32MemAt s bPtr b ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => FbMidBase E rPtr bPtr sp1 s₀ s ∧
      Word64At s bPtr (le64OfBytes b 0) ∧ Word64At s (bPtr + 8#64) (le64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 2 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ s.regs.gpr[8] = le64OfBytes b 0 ∧
      Word64At s (bPtr + 8#64) (le64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 3 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ s.regs.gpr[8] = le64OfBytes b 0 ∧
      Word64At s (bPtr + 8#64) (le64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 4 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ s.regs.gpr[8] = be64OfBytes b 0 ∧
      Word64At s (bPtr + 8#64) (le64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 5 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (bPtr + 8#64) (le64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 6 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      s.regs.gpr[8] = le64OfBytes b 8 ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 7 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      s.regs.gpr[8] = be64OfBytes b 8 ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 8 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧
      Word64At s (bPtr + 16#64) (le64OfBytes b 16) ∧ Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 9 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧ s.regs.gpr[8] = le64OfBytes b 16 ∧
      Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 10 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧ s.regs.gpr[8] = be64OfBytes b 16 ∧
      Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 11 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧ Word64At s (rPtr + 8#64) (be64OfBytes b 16) ∧
      Word64At s (bPtr + 24#64) (le64OfBytes b 24)
  | 12 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧ Word64At s (rPtr + 8#64) (be64OfBytes b 16) ∧
      s.regs.gpr[8] = le64OfBytes b 24
  | 13 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ Word64At s (rPtr + 24#64) (be64OfBytes b 0) ∧
      Word64At s (rPtr + 16#64) (be64OfBytes b 8) ∧ Word64At s (rPtr + 8#64) (be64OfBytes b 16) ∧
      s.regs.gpr[8] = be64OfBytes b 24
  | 14 => FbMidBase E rPtr bPtr sp1 s₀ s ∧ FeMemAt s rPtr (fromBytes4 b)
  | 15 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s sp1 16 ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s rPtr (feNorm (fromBytes4 b)) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.SP_EL0 = sp1 + 16#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      CalleeFrame.StackBudget E s sp1 16 ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s rPtr (feFromBytes b) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)

private theorem rev_step_eval (s : State) (v : BitVec 64) (h8 : s.regs.gpr[8] = v) :
    IsaWitness.Forms.Impl.Forms.Reversal.Byte.value .X64 8 (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) =
      rev64 v := by
  rw [rev64_eq_byteSwapX64]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (8 : BitVec 5).toNat ≠ 31),
    Vector.getElem?_eq_getElem (by decide : (8 : BitVec 5).toNat < 31), Option.getD_some]
  rw [gprVec_projRegs_bv s 8 8 (by decide) rfl, h8]

/-- Full binary-to-math `Region.Contract` for `ct_fe_from_bytes` (entry `pcAt base 0` to `ret` at `pcAt base 16`). -/
theorem ct_fe_from_bytes_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base normTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 14 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 14) normTarget blW blImm)
    (rPtr bPtr sp1 : BitVec 64) (b : Nat → BitVec 8) (s₀ : State)
    (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjRB : Disjoint32 rPtr bPtr)
    (hdisjBS : ∀ j < 32, ¬ InFoot sp1 16 (bPtr + BitVec.ofNat 64 j))
    (hdisjRS : ∀ j < 32, ¬ InFoot sp1 16 (rPtr + BitVec.ofNat 64 j))
    (hnorm : NormOnRCalleeContract E normTarget (pcAt base 15) rPtr sp1 (fromBytes4 b) s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => FromBytesState E rPtr bPtr sp1 b s₀ s 0)
      (fun t => FromBytesState E rPtr bPtr sp1 b s₀ t 16) := by
  refine walk_run E base (fun i s => FromBytesState E rPtr bPtr sp1 b s₀ s i) ?_
  intro i hi
  have hi16 : i < 16 := by change i + 1 < 17 at hi; omega
  have hpc := fb_pcAt_succ base i
  match i, hi16 with
  | 0, _ => -- stp x29, x30, [sp, #-16]!
    have hmem := hcode 0 (by decide) (by decide)
    have hnext := hcode 1 (by decide) (by decide)
    have hcont := fb_cont (i := 0) (by decide)
    have hnr := (fb_facts (i := 0) (by decide)).nr
    refine step_stpPre_contract good hdet hmem hnext hcont hpc ⟨1, 126, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, hbRead, hrRead, hrWrite, hb, hmem0⟩
    have hpa : pairAddr s ⟨1, 126, 30, 31, 29⟩ = sp1 := by
      change s.regs.SP_EL0 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1
      rw [hsp, add16_stpPre_fb]
    have hw0stk : StoreAccess s sp1 16 := by simpa using hstk.w16 0 (by decide)
    refine ⟨⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, rfl, hnr,
      formAvoidsOkPL_append_left hcont.av, cur.bt, cur.small, cur.sep,
      by rw [hpa]; exact hw0stk.alias,
      by rw [hsp]; exact hstk.alignBits 1 (by decide),
      by rw [hpa]; exact hw0stk.wr,
      by rw [hpa]; exact hstk.alignBot,
      by rw [hpa]; exact hw0stk.low⟩,
      fun q hq => by rw [hpa] at hq; exact hstk.inW q hq, ?_⟩
    intro t rt hw
    have hbLow := hbRead.low
    have hb0 : Word64At s bPtr (le64OfBytes b 0) := by simpa [BitVec.add_zero] using word64At_of_bytes32At hb (k := 0) (by decide)
    have hb1 := word64At_of_bytes32At hb (k := 1) (by decide)
    have hb2 := word64At_of_bytes32At hb (k := 2) (by decide)
    have hb3 := word64At_of_bytes32At hb (k := 3) (by decide)
    refine ⟨⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], rt.sp.trans hpa,
      fun reg hreg h19 _ => by rw [rt.gpr, hcal reg hreg h19],
      by have hw0 := word64At_of_stpPre_lo rt; rw [hpa] at hw0
         have hd0 : storeData 64 (⟨1, 126, 30, 31, 29⟩ : StpPre.Fields).Rt s.regs = s₀.regs.gpr[29] := by
           change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
         rw [hd0] at hw0; exact hw0,
      by have hw1 := word64At_of_stpPre_hi rt; rw [hpa] at hw1
         have hd1 : storeData 64 (⟨1, 126, 30, 31, 29⟩ : StpPre.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
           change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
         rw [hd1] at hw1; exact hw1,
      hstk.carry hw, hbRead.carry hw, hrRead.carry hw, hrWrite.carry hw,
      fun q hlo _ hnotS => by rw [rt.frame q hlo (by rw [hpa]; exact hnotS), el0ReadByte_seeReset, hmem0 q hlo]⟩,
      word64At_frame_of_stpPre rt (by omega) (fun j hj => by rw [hpa]; exact hdisjBS j (by omega)) hb0,
      word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => by rw [hpa]; have := hdisjBS (8 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) hb1,
      word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => by rw [hpa]; have := hdisjBS (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) hb2,
      word64At_frame_of_stpPre rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => by rw [hpa]; have := hdisjBS (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this) hb3⟩
  | 1, _ => -- ldr x8, [x1, #0]
    have hmem := hcode 1 (by decide) (by decide)
    have hnext := hcode 2 (by decide) (by decide)
    have hcont := fb_cont (i := 1) (by decide)
    have hnr := (fb_facts (i := 1) (by decide)).nr
    refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 0, 1, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide) ?_
    intro s _ cur ⟨hb, hb0, hb1, hb2, hb3⟩
    refine ⟨le64OfBytes b 0, fb_loadView (k := 0) (by decide) cur hcont hnr hb.x1 hb.bRead (by simpa [BitVec.add_zero] using hb0), ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide),
      by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb1,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb2,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩
  | 2, _ => -- add x29, sp, #0
    have hmem := hcode 2 (by decide) (by decide)
    have hnext := hcode 3 (by decide) (by decide)
    have hcont := fb_cont (i := 2) (by decide)
    have hnr := (fb_facts (i := 2) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hb, h8, hb1, hb2, hb3⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hbLow := hb.bRead.low
    refine ⟨29, _, _, t, rt, fun hw => ⟨hb.of_reg rt hw (by decide) (by decide) (Or.inr rfl),
      by rw [rt.out.2.1, setIfInBounds_ne_fb _ (by omega) (by decide), h8],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb1,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩⟩
  | 3, _ => -- rev x8, x8
    have hmem := hcode 3 (by decide) (by decide)
    have hnext := hcode 4 (by decide) (by decide)
    have hcont := fb_cont (i := 3) (by decide)
    have hnr := (fb_facts (i := 3) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hb, h8, hb1, hb2, hb3⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 8, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hbLow := hb.bRead.low
    refine ⟨8, _, _, t, rt, fun hw => ⟨hb.of_reg rt hw (by decide) (by decide) (Or.inl (by decide)),
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), rev_step_eval s _ h8]
         exact rev64_eq_be64OfBytes b 0 _ (fun j hj => le64OfBytes_extract b 0 hj),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb1,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩⟩
  | 4, _ => -- str x8, [x0, #24]
    have hmem := hcode 4 (by decide) (by decide)
    have hnext := hcode 5 (by decide) (by decide)
    have hcont := fb_cont (i := 4) (by decide)
    have hnr := (fb_facts (i := 4) (by decide)).nr
    refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 3, 0, 8⟩ (by decide +kernel) (by decide +kernel) ?_
    intro s _ cur ⟨hb, h8, hb1, hb2, hb3⟩
    have hva : storeVAB (⟨1, 3, 0, 8⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 3, 0, 8⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 3) := by
      change s.regs.gpr[0] + 24#64 = _; rw [hb.x0]
    have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 3, 0, 8⟩) (⟨1, 3, 0, 8⟩ : StrImmU.Fields).Rt s.regs) = be64OfBytes b 0 := by
      change s.regs.gpr[8] = _; exact h8
    rw [hva]
    refine ⟨fb_writeGuard (k := 3) (by decide) cur hcont hnr hb.rWrite,
      fun q hq => hb.rWrite.inW8 (k := 3) (by decide) hq, ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_str (k := 3) (by decide) hdisjRS rt hw,
      by rw [← hdata]; exact word64At_of_writePost rt,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 3) (k₂ := 1) (by decide) (by decide)) hb1,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 3) (k₂ := 2) (by decide) (by decide)) hb2,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 3) (k₂ := 3) (by decide) (by decide)) hb3⟩
  | 5, _ => -- ldr x8, [x1, #8]
    have hmem := hcode 5 (by decide) (by decide)
    have hnext := hcode 6 (by decide) (by decide)
    have hcont := fb_cont (i := 5) (by decide)
    have hnr := (fb_facts (i := 5) (by decide)).nr
    refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 1, 1, 8⟩ (by decide +kernel) (by decide +kernel) (by decide) ?_
    intro s _ cur ⟨hb, ho3, hb1, hb2, hb3⟩
    refine ⟨le64OfBytes b 8, fb_loadView (k := 1) (by decide) cur hcont hnr hb.x1 hb.bRead hb1, ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide),
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb2,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩
  | 6, _ => -- rev x8, x8
    have hmem := hcode 6 (by decide) (by decide)
    have hnext := hcode 7 (by decide) (by decide)
    have hcont := fb_cont (i := 6) (by decide)
    have hnr := (fb_facts (i := 6) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hb, ho3, h8, hb2, hb3⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 8, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hbLow := hb.bRead.low
    refine ⟨8, _, _, t, rt, fun hw => ⟨hb.of_reg rt hw (by decide) (by decide) (Or.inl (by decide)),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), rev_step_eval s _ h8]
         exact rev64_eq_be64OfBytes b 8 _ (fun j hj => le64OfBytes_extract b 8 hj),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩⟩
  | 7, _ => -- str x8, [x0, #16]
    have hmem := hcode 7 (by decide) (by decide)
    have hnext := hcode 8 (by decide) (by decide)
    have hcont := fb_cont (i := 7) (by decide)
    have hnr := (fb_facts (i := 7) (by decide)).nr
    refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 2, 0, 8⟩ (by decide +kernel) (by decide +kernel) ?_
    intro s _ cur ⟨hb, ho3, h8, hb2, hb3⟩
    have hva : storeVAB (⟨1, 2, 0, 8⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 2, 0, 8⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 2) := by
      change s.regs.gpr[0] + 16#64 = _; rw [hb.x0]
    have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 2, 0, 8⟩) (⟨1, 2, 0, 8⟩ : StrImmU.Fields).Rt s.regs) = be64OfBytes b 8 := by
      change s.regs.gpr[8] = _; exact h8
    rw [hva]
    refine ⟨fb_writeGuard (k := 2) (by decide) cur hcont hnr hb.rWrite,
      fun q hq => hb.rWrite.inW8 (k := 2) (by decide) hq, ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_str (k := 2) (by decide) hdisjRS rt hw,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (disjoint_foot8_of_ne_limb hrLow (k₁ := 2) (k₂ := 3) (by decide) (by decide) (by decide)) ho3,
      by rw [← hdata]; exact word64At_of_writePost rt,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 2) (k₂ := 2) (by decide) (by decide)) hb2,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 2) (k₂ := 3) (by decide) (by decide)) hb3⟩
  | 8, _ => -- ldr x8, [x1, #16]
    have hmem := hcode 8 (by decide) (by decide)
    have hnext := hcode 9 (by decide) (by decide)
    have hcont := fb_cont (i := 8) (by decide)
    have hnr := (fb_facts (i := 8) (by decide)).nr
    refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 2, 1, 8⟩ (by decide +kernel) (by decide +kernel) (by decide) ?_
    intro s _ cur ⟨hb, ho3, ho2, hb2, hb3⟩
    refine ⟨le64OfBytes b 16, fb_loadView (k := 2) (by decide) cur hcont hnr hb.x1 hb.bRead hb2, ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide),
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho2,
      by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩
  | 9, _ => -- rev x8, x8
    have hmem := hcode 9 (by decide) (by decide)
    have hnext := hcode 10 (by decide) (by decide)
    have hcont := fb_cont (i := 9) (by decide)
    have hnr := (fb_facts (i := 9) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hb, ho3, ho2, h8, hb3⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 8, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hbLow := hb.bRead.low
    refine ⟨8, _, _, t, rt, fun hw => ⟨hb.of_reg rt hw (by decide) (by decide) (Or.inl (by decide)),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho2,
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), rev_step_eval s _ h8]
         exact rev64_eq_be64OfBytes b 16 _ (fun j hj => le64OfBytes_extract b 16 hj),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb3⟩⟩
  | 10, _ => -- str x8, [x0, #8]
    have hmem := hcode 10 (by decide) (by decide)
    have hnext := hcode 11 (by decide) (by decide)
    have hcont := fb_cont (i := 10) (by decide)
    have hnr := (fb_facts (i := 10) (by decide)).nr
    refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 1, 0, 8⟩ (by decide +kernel) (by decide +kernel) ?_
    intro s _ cur ⟨hb, ho3, ho2, h8, hb3⟩
    have hva : storeVAB (⟨1, 1, 0, 8⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 1, 0, 8⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 1) := by
      change s.regs.gpr[0] + 8#64 = _; rw [hb.x0]
    have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 1, 0, 8⟩) (⟨1, 1, 0, 8⟩ : StrImmU.Fields).Rt s.regs) = be64OfBytes b 16 := by
      change s.regs.gpr[8] = _; exact h8
    rw [hva]
    refine ⟨fb_writeGuard (k := 1) (by decide) cur hcont hnr hb.rWrite,
      fun q hq => hb.rWrite.inW8 (k := 1) (by decide) hq, ?_⟩
    intro t rt hw
    have hbLow := hb.bRead.low
    refine ⟨hb.of_str (k := 1) (by decide) hdisjRS rt hw,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (disjoint_foot8_of_ne_limb hrLow (k₁ := 1) (k₂ := 3) (by decide) (by decide) (by decide)) ho3,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (disjoint_foot8_of_ne_limb hrLow (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide)) ho2,
      by rw [← hdata]; exact word64At_of_writePost rt,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fb_disj_r_b hrLow hbLow hdisjRB (k₁ := 1) (k₂ := 3) (by decide) (by decide)) hb3⟩
  | 11, _ => -- ldr x8, [x1, #24]
    have hmem := hcode 11 (by decide) (by decide)
    have hnext := hcode 12 (by decide) (by decide)
    have hcont := fb_cont (i := 11) (by decide)
    have hnr := (fb_facts (i := 11) (by decide)).nr
    refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 3, 1, 8⟩ (by decide +kernel) (by decide +kernel) (by decide) ?_
    intro s _ cur ⟨hb, ho3, ho2, ho1, hb3⟩
    refine ⟨le64OfBytes b 24, fb_loadView (k := 3) (by decide) cur hcont hnr hb.x1 hb.bRead hb3, ?_⟩
    intro t rt hw
    refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide),
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho2,
      word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho1,
      by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl⟩
  | 12, _ => -- rev x8, x8
    have hmem := hcode 12 (by decide) (by decide)
    have hnext := hcode 13 (by decide) (by decide)
    have hcont := fb_cont (i := 12) (by decide)
    have hnr := (fb_facts (i := 12) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hb, ho3, ho2, ho1, h8⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 8, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    refine ⟨8, _, _, t, rt, fun hw => ⟨hb.of_reg rt hw (by decide) (by decide) (Or.inl (by decide)),
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho3,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho1,
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), rev_step_eval s _ h8]
         exact rev64_eq_be64OfBytes b 24 _ (fun j hj => le64OfBytes_extract b 24 hj)⟩⟩
  | 13, _ => -- str x8, [x0, #0]
    have hmem := hcode 13 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := fb_cont (i := 13) (by decide)
    have hnr := (fb_facts (i := 13) (by decide)).nr
    refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 0, 0, 8⟩ (by decide +kernel) (by decide +kernel) ?_
    intro s _ cur ⟨hb, ho3, ho2, ho1, h8⟩
    have hva : storeVAB (⟨1, 0, 0, 8⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 0, 0, 8⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 0) := by
      change s.regs.gpr[0] + 0#64 = _; rw [hb.x0]
    have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 0, 0, 8⟩) (⟨1, 0, 0, 8⟩ : StrImmU.Fields).Rt s.regs) = be64OfBytes b 24 := by
      change s.regs.gpr[8] = _; exact h8
    rw [hva]
    refine ⟨fb_writeGuard (k := 0) (by decide) cur hcont hnr hb.rWrite,
      fun q hq => hb.rWrite.inW8 (k := 0) (by decide) hq, ?_⟩
    intro t rt hw
    refine ⟨hb.of_str (k := 0) (by decide) hdisjRS rt hw,
      ⟨by change Word64At t rPtr (be64OfBytes b 24); rw [← hdata]; have h0 := word64At_of_writePost rt
          have hz : rPtr + BitVec.ofNat 64 (8 * 0) = rPtr := BitVec.add_zero rPtr
          rw [hz] at h0; exact h0,
       word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (disjoint_foot8_of_ne_limb hrLow (k₁ := 0) (k₂ := 1) (by decide) (by decide) (by decide)) ho1,
       word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (disjoint_foot8_of_ne_limb hrLow (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide)) ho2,
       word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
         (disjoint_foot8_of_ne_limb hrLow (k₁ := 0) (k₂ := 3) (by decide) (by decide) (by decide)) ho3⟩⟩
  | 14, _ => -- bl ct_fe_norm
    rw [← hpc]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (hpc ▸ hnorm) (fun t ht => ht)
    intro s u hpcS ⟨hb, hfe⟩ ru hw _
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
    have hlow16 := hb.stk.low
    refine ⟨
      by rw [ru.gpr, Vector.getElem_set]; exact hb.x0,
      by rw [ru.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcS],
      ru.sp.trans hb.sp,
      fun reg hreg h19 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hb.callee reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (by omega) hb.w29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hb.w30,
      hb.stk.carry hw, hb.rRead.carry hw, hb.rWrite.toFeWriteAccess.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) hfe.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.2⟩,
      fun q hlo hnotR hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnotR hnotS]⟩
  | 15, _ => -- ldp x29, x30, [sp], #16
    have hmem := hcode 15 (by decide) (by decide)
    have hnext := hcode 16 (by decide) (by decide)
    have hcont := fb_cont (i := 15) (by decide)
    have hnr := (fb_facts (i := 15) (by decide)).nr
    refine step_ldpPost_contract good hdet hmem hnext hcont hpc ⟨1, 2, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hsp, hcal, hw29, hw30, hstk, hrRead, hrWrite, hr, hmem0⟩
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30],
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl,
       by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, cur.small,
       by rw [hsp]; simpa using hstk.alignBits 0 (by decide),
       by rw [hsp]; exact ldpView_of_word64At cur.sep hw29 hw30 hstk.normal hstk.low⟩, ?_⟩
    intro t rt hw
    refine ⟨by rw [rt.sp, hsp]; rfl, ?_, hstk.carry hw, hrRead.carry hw, hrWrite.carry hw,
      ⟨word64At_frame_of_noWrite rt.frame (by omega) hr.1,
       word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.1,
       word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.2.1,
       word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hr.2.2.2⟩,
      fun q hlo hnotR hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotR hnotS]⟩
    intro reg hreg h19
    by_cases h29 : reg < 29
    · rw [rt.gpr, setIfInBounds_ne_fb _ hreg (by change reg ≠ 30; omega),
          setIfInBounds_ne_fb _ hreg (by change reg ≠ 29; omega)]
      exact hcal reg hreg h19 h29
    · by_cases heq29 : reg = 29
      · subst heq29; rw [rt.gpr, setIfInBounds_ne_fb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
      · have heq30 : reg = 30 := by omega
        subst heq30; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
  | _ + 16, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
