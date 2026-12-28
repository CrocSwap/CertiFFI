/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ClangBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmovWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static

/-! Binary-to-math functional correctness contract for `ct_fe_cmov` (26w straight-line,
supports full `r = a` aliasing and disjoint `r, a`). Joins generated `CtFeCmovWalk.walk_run`
with `FE.ClangBridge.cmov_clang_eq` and `FE.Spec.FeMemAt`. -/

open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.Walk (maskX)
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
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmov
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmovWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

private theorem cmov_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem cmov_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt cmov_checked hi

private theorem pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Disjointness of two 32-byte `fe_t` buffers. -/
def Disjoint32 (p q : BitVec 64) : Prop :=
  p.toNat + 32 ≤ q.toNat ∨ q.toNat + 32 ≤ p.toNat

/-- Limb `k₂` of `aPtr` is disjoint from limb `k₁` of `rPtr` whenever `k₁ ≠ k₂` and
either `rPtr = aPtr` or `Disjoint32 rPtr aPtr`. -/
theorem disjoint_foot8_of_alias {rPtr aPtr : BitVec 64}
    (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55) (haLow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (halias : rPtr = aPtr ∨ Disjoint32 rPtr aPtr)
    {k₁ k₂ : Nat} (hk₁ : k₁ < 4) (hk₂ : k₂ < 4) (hne : k₁ ≠ k₂) :
    ∀ j < 8, ¬ InFoot (rPtr + BitVec.ofNat 64 (8 * k₁)) 8
      (aPtr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j) := by
  rcases halias with rfl | hdisj
  · exact disjoint_foot8_of_ne_limb hrLow hk₁ hk₂ hne
  · intro j hj ⟨i, hi, heq⟩
    have ha : (aPtr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb : (rPtr + BitVec.ofNat 64 (8 * k₁) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnat := tagEq_low_toNat ha hb heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rcases hdisj with h | h <;> omega

/-- Persistent invariant across all 26 instructions of `ct_fe_cmov`. -/
structure CmovBase (E : Env) (rPtr aPtr : BitVec 64) (s₀ s : State) : Prop where
  x0 : s.regs.gpr[0] = rPtr
  x1 : s.regs.gpr[1] = aPtr
  sp : s.regs.SP_EL0 = s₀.regs.SP_EL0
  callee : ∀ r (hr : r < 31), 19 ≤ r → s.regs.gpr[r] = s₀.regs.gpr[r]
  rRead : FeReadAccess s rPtr
  aRead : FeReadAccess s aPtr
  rWrite : FeWrite8Access E s rPtr
  memFrame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q →
    el0ReadByte? s q = el0ReadByte? s₀ q

private theorem setIfInBounds_ne (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

private theorem CmovBase.of_reg {E : Env} {rPtr aPtr : BitVec 64} {s₀ s t : State}
    {w : BitVec 32} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hb : CmovBase E rPtr aPtr s₀ s) (r : RegPost s t w d v fl)
    (hw : Walks (seeReset s) (seeReset t))
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdC : d < 19) :
    CmovBase E rPtr aPtr s₀ t where
  x0 := by rw [r.out.2.1, setIfInBounds_ne _ (by omega) (by omega), hb.x0]
  x1 := by rw [r.out.2.1, setIfInBounds_ne _ (by omega) (by omega), hb.x1]
  sp := r.out.2.2.2.1.trans hb.sp
  callee := fun reg hreg h19 => by
    rw [r.out.2.1, setIfInBounds_ne _ hreg (by omega), hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  aRead := hb.aRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    rw [r.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem CmovBase.of_ldp {E : Env} {rPtr aPtr : BitVec 64} {s₀ s t : State}
    {x : LdpOffset.Fields} {lo hi : BitVec 64}
    (hb : CmovBase E rPtr aPtr s₀ s) (r : PairResult s t x lo hi)
    (hw : Walks (seeReset s) (seeReset t))
    (ht0 : x.Rt.toNat ≠ 0) (ht1 : x.Rt.toNat ≠ 1) (htC : x.Rt.toNat < 19)
    (ht20 : x.Rt2.toNat ≠ 0) (ht21 : x.Rt2.toNat ≠ 1) (ht2C : x.Rt2.toNat < 19) :
    CmovBase E rPtr aPtr s₀ t where
  x0 := by
    rw [r.gpr, setIfInBounds_ne _ (by omega) (by omega), setIfInBounds_ne _ (by omega) (by omega), hb.x0]
  x1 := by
    rw [r.gpr, setIfInBounds_ne _ (by omega) (by omega), setIfInBounds_ne _ (by omega) (by omega), hb.x1]
  sp := r.sp.trans hb.sp
  callee := fun reg hreg h19 => by
    rw [r.gpr, setIfInBounds_ne _ hreg (by omega), setIfInBounds_ne _ hreg (by omega), hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  aRead := hb.aRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    rw [r.frame q hlo, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem CmovBase.of_ldr {E : Env} {rPtr aPtr : BitVec 64} {s₀ s t : State}
    {rt : BitVec 5} {v : BitVec 64}
    (hb : CmovBase E rPtr aPtr s₀ s) (r : LoadPost s t rt v)
    (hw : Walks (seeReset s) (seeReset t))
    (ht0 : rt.toNat ≠ 0) (ht1 : rt.toNat ≠ 1) (htC : rt.toNat < 19) :
    CmovBase E rPtr aPtr s₀ t where
  x0 := by rw [r.gpr, setIfInBounds_ne _ (by omega) (by omega), hb.x0]
  x1 := by rw [r.gpr, setIfInBounds_ne _ (by omega) (by omega), hb.x1]
  sp := r.kept.1.1.trans hb.sp
  callee := fun reg hreg h19 => by
    rw [r.gpr, setIfInBounds_ne _ hreg (by omega), hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  aRead := hb.aRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    rw [r.frame q hlo, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem CmovBase.of_str {E : Env} {rPtr aPtr : BitVec 64} {s₀ s t : State}
    {k : Nat} (hk : k < 4) {v : BitVec 64}
    (hb : CmovBase E rPtr aPtr s₀ s)
    (r : WritePost s t (rPtr + BitVec.ofNat 64 (8 * k)) 8 v)
    (hw : Walks (seeReset s) (seeReset t)) :
    CmovBase E rPtr aPtr s₀ t where
  x0 := by rw [r.gpr, hb.x0]
  x1 := by rw [r.gpr, hb.x1]
  sp := r.kept.1.1.trans hb.sp
  callee := fun reg hreg h19 => by rw [r.gpr, hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  aRead := hb.aRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    have hnot8 : ¬ InFoot (rPtr + BitVec.ofNat 64 (8 * k)) 8 q :=
      fun h => hnot (inFoot_sub (by omega) h)
    rw [r.frame q hlo hnot8, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

/-- Helper to build `LoadView` for 64-bit `ldr xRt, [x1, #(8*k)]`. -/
private theorem cmov_loadView {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {aPtr v : BitVec 64} {k : Nat} (hk : k < 4)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hx1 : s.regs.gpr[1] = aPtr) (haRead : FeReadAccess s aPtr)
    (hword : Word64At s (aPtr + BitVec.ofNat 64 (8 * k)) v) :
    LoadView s w LdrImmU.form.seeIndex 64 1#5 (BitVec.ofNat 64 (8 * k)) v := by
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal 1#5 s.regs + BitVec.ofNat 64 (8 * k) =
      aPtr + BitVec.ofNat 64 (8 * k) := by
    change s.regs.gpr[1] + BitVec.ofNat 64 (8 * k) = _
    rw [hx1]
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by intro h; simp at h, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_, ?_, ?_⟩
  · rintro u ⟨f, draw, reach⟩
    obtain ⟨_, _, _, B⟩ := cur.ready.start
    exact site_bti IsaWitness.Export.S4.s4_fetchInstr LdrImmU.form.seeIndex B.H reach cur.bt
  · intro i hi
    rw [hbase, el0ReadByte_seeReset]
    exact hword i hi
  · intro i hi
    rw [hbase]
    change i < 8 at hi
    have h1 := haRead.normal (8 * k + i) (by omega)
    simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
  · rw [hbase]
    change (aPtr + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 55
    have hlow := haRead.low
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [hbase]
    exact isAligned_add8 haRead.align k

/-- Helper to build `WriteGuard` for 64-bit `str xRt, [x0, #(8*k)]`. -/
private theorem cmov_writeGuard {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {rPtr : BitVec 64} {k : Nat} (hk : k < 4)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hrWrite : FeWrite8Access E s rPtr) :
    WriteGuard s w 0#5 (rPtr + BitVec.ofNat 64 (8 * k)) 8 := by
  have hacc := hrWrite.w8 k hk
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, ?_, cur.sep, hacc.alias,
    by intro h; simp at h, hacc.wr, isAligned_add8 hrWrite.align k,
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), hacc.low⟩
  intro c hc
  exact cur.small c hc

private abbrev cmovBit (flag : BitVec 64) : BitVec 64 := flag &&& 1#64
private abbrev cmovM (flag : BitVec 64) : BitVec 64 := 0#64 - cmovBit flag
private abbrev cmovNM (flag : BitVec 64) : BitVec 64 := cmovBit flag - 1#64
private abbrev cmovLimb (r a flag : BitVec 64) : BitVec 64 :=
  (a &&& cmovM flag) ||| (r &&& cmovNM flag)

private abbrev cmovOut (r a : Limbs4) (flag : BitVec 64) : Limbs4 :=
  ⟨cmovLimb r.d0 a.d0 flag, cmovLimb r.d1 a.d1 flag,
   cmovLimb r.d2 a.d2 flag, cmovLimb r.d3 a.d3 flag⟩

private theorem cmovOut_eq (r a : Limbs4) (flag : BitVec 64) :
    cmovOut r a flag = if flag &&& 1#64 = 0#64 then r else a := by
  have h0 := cmov_clang_eq r.d0 a.d0 flag
  have h1 := cmov_clang_eq r.d1 a.d1 flag
  have h2 := cmov_clang_eq r.d2 a.d2 flag
  have h3 := cmov_clang_eq r.d3 a.d3 flag
  dsimp only at h0 h1 h2 h3
  unfold cmovOut cmovLimb cmovM cmovNM cmovBit
  rw [h0, h1, h2, h3]
  have hbit : (flag &&& 1#64) = 0#64 ∨ (flag &&& 1#64) = 1#64 := by
    cases hb0 : flag[0]
    · left; apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [hb0]
      · simp [hi0]
    · right; apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [hb0]
      · simp [hi0]
  cases r; cases a
  rcases hbit with hb | hb
  · rw [hb, BitVec.sub_zero]
    simp only [↓reduceIte, maskSelect64_zero]
  · have h1 : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
    have hnot : ~~~(BitVec.allOnes 64) = 0#64 := by decide
    rw [hb, h1]
    split
    · contradiction
    · simp only [maskSelect64, hnot, BitVec.and_zero, BitVec.zero_or, BitVec.and_allOnes]

/-- Per-instruction register + memory state invariant for `ct_fe_cmov` (indices `0..25`). -/
private def CmovState (r a : Limbs4) (flag rPtr aPtr : BitVec 64) (s : State) : Nat → Prop
  | 0 => s.regs.gpr[2] = flag ∧ FeMemAt s rPtr r ∧ FeMemAt s aPtr a
  | 1 => s.regs.gpr[2] = flag ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[12] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧ FeMemAt s aPtr a
  | 2 => s.regs.gpr[8] = cmovBit flag ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[12] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧ FeMemAt s aPtr a
  | 3 => s.regs.gpr[8] = cmovBit flag ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[12] = r.d1 ∧
      s.regs.gpr[10] = a.d0 ∧ Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 4 => s.regs.gpr[8] = cmovBit flag ∧ s.regs.gpr[11] = cmovM flag ∧ s.regs.gpr[9] = r.d0 ∧
      s.regs.gpr[12] = r.d1 ∧ s.regs.gpr[10] = a.d0 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 5 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧ s.regs.gpr[9] = r.d0 ∧
      s.regs.gpr[12] = r.d1 ∧ s.regs.gpr[10] = a.d0 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 6 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = (r.d0 &&& cmovNM flag) ∧ s.regs.gpr[12] = r.d1 ∧ s.regs.gpr[10] = a.d0 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 7 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = (r.d0 &&& cmovNM flag) ∧ s.regs.gpr[12] = r.d1 ∧
      s.regs.gpr[10] = (a.d0 &&& cmovM flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 8 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = cmovLimb r.d0 a.d0 flag ∧ s.regs.gpr[12] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 9 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = cmovLimb r.d0 a.d0 flag ∧ s.regs.gpr[10] = (r.d1 &&& cmovNM flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 10 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d1 &&& cmovNM flag) ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 8#64) a.d1 ∧ Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 11 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d1 &&& cmovNM flag) ∧ s.regs.gpr[9] = a.d1 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 12 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d1 &&& cmovNM flag) ∧ s.regs.gpr[9] = (a.d1 &&& cmovM flag) ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 13 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = cmovLimb r.d1 a.d1 flag ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3 ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 14 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = cmovLimb r.d1 a.d1 flag ∧ s.regs.gpr[10] = r.d2 ∧ s.regs.gpr[12] = r.d3 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 15 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = r.d2 ∧ s.regs.gpr[12] = r.d3 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3
  | 16 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = r.d2 ∧ s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[9] = a.d2 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 24#64) a.d3
  | 17 => s.regs.gpr[8] = cmovNM flag ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d2 &&& cmovNM flag) ∧ s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[9] = a.d2 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 24#64) a.d3
  | 18 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d2 &&& cmovNM flag) ∧ s.regs.gpr[9] = a.d2 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 24#64) a.d3
  | 19 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[10] = (r.d2 &&& cmovNM flag) ∧ s.regs.gpr[9] = (a.d2 &&& cmovM flag) ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 24#64) a.d3
  | 20 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = cmovLimb r.d2 a.d2 flag ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (aPtr + 24#64) a.d3
  | 21 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧ s.regs.gpr[11] = cmovM flag ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (rPtr + 16#64) (cmovLimb r.d2 a.d2 flag) ∧ Word64At s (aPtr + 24#64) a.d3
  | 22 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧ s.regs.gpr[11] = cmovM flag ∧
      s.regs.gpr[9] = a.d3 ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (rPtr + 16#64) (cmovLimb r.d2 a.d2 flag)
  | 23 => s.regs.gpr[8] = (r.d3 &&& cmovNM flag) ∧
      s.regs.gpr[9] = (a.d3 &&& cmovM flag) ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (rPtr + 16#64) (cmovLimb r.d2 a.d2 flag)
  | 24 => s.regs.gpr[8] = cmovLimb r.d3 a.d3 flag ∧
      Word64At s rPtr (cmovLimb r.d0 a.d0 flag) ∧ Word64At s (rPtr + 8#64) (cmovLimb r.d1 a.d1 flag) ∧
      Word64At s (rPtr + 16#64) (cmovLimb r.d2 a.d2 flag)
  | _ => FeMemAt s rPtr (cmovOut r a flag)

private theorem cmov_op_plain {i : Nat} (hi : i < 25) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => exact ⟨rfl, rfl⟩
  | _ + 25, h => omega

private theorem cmov_cont {i : Nat} (hi : i < 25) : Continues (words i) := by
  have f := cmov_facts (Nat.lt_trans hi (by decide : 25 < count))
  have ⟨htls, hloc⟩ := cmov_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

/-- Full binary-to-math `Region.Contract` for `ct_fe_cmov` (entry `pcAt base 0` to `ret` at `pcAt base 25`). -/
theorem ct_fe_cmov_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base : BitVec 64)
    (hcode : ∀ i < count, E.code (pcAt base i) (words i))
    (rPtr aPtr flag : BitVec 64) (r a : Limbs4) (s₀ : State)
    (halias : rPtr = aPtr ∨ Disjoint32 rPtr aPtr) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => CmovBase E rPtr aPtr s₀ s ∧ s.regs.gpr[2] = flag ∧ FeMemAt s rPtr r ∧ FeMemAt s aPtr a)
      (fun t => CmovBase E rPtr aPtr s₀ t ∧ FeMemAt t rPtr (if flag &&& 1#64 = 0#64 then r else a)) := by
  have hwalk := walk_run E base (fun i s => CmovBase E rPtr aPtr s₀ s ∧ CmovState r a flag rPtr aPtr s i) ?_
  · refine Contract.conseq (fun s h => h) hwalk (fun t ⟨hb, hs⟩ => ?_)
    rw [← cmovOut_eq r a flag]
    exact ⟨hb, hs⟩
  · intro i hi
    have hmem := hcode i (Nat.lt_of_succ_lt hi)
    have hnext := hcode (i + 1) hi
    have hpc := pcAt_succ base i
    have hi25 : i < 25 := by change i + 1 < 26 at hi; omega
    have hcont := cmov_cont hi25
    have hnr := (cmov_facts (by change i + 1 < 26 at hi; omega)).nr
    match i, hi25 with
    | 0, _ => -- ldp x9, x12, [x0, #0]
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 12, 0, 9⟩ ?_
      intro s _ cur ⟨hb, h2, hr, ha⟩
      refine ⟨r.d0, r.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
        hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 12, 0, 9⟩ : LdpOffset.Fields).Rn s.regs + LdpOffset.offset ⟨1, 0, 12, 0, 9⟩ = rPtr := by
          change s.regs.gpr[0] + 0#64 = rPtr; rw [hb.x0, BitVec.add_zero]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hr.1 hr.2.1
          (fun j hj => hb.rRead.normal j (by omega)) (by have := hb.rRead.low; omega)
      · intro t rt hw
        have hrLow := hb.rRead.low; have haLow := hb.aRead.low
        refine ⟨hb.of_ldp rt hw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), setIfInBounds_ne _ (by omega) (by decide), h2]
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
        · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr.2.2.1
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr.2.2.2
        · exact ⟨word64At_frame_of_noWrite rt.frame (by omega) ha.1,
            word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.1,
            word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.2.1,
            word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.2.2⟩
    | 1, _ => -- and x8, x2, #1
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h2, h9, h12, hr2, hr3, ha⟩
      have hm : (IsaWitness.Forms.Impl.Forms.LogicalImm.masks ⟨1, 1, 0, 0, 2, 8⟩).isSome = true := by decide +kernel
      obtain ⟨t, _, _, rt⟩ := andImm cur.ready (cur.guard hcont hnr) ⟨1, 1, 0, 0, 2, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm (by decide)
      have hval : Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG
          .LogicalOp_AND 2 ((IsaWitness.Forms.Impl.Forms.LogicalImm.masks ⟨1, 1, 0, 0, 2, 8⟩).get hm).1
          (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) 64 = cmovBit flag := by
        have hmask : ((IsaWitness.Forms.Impl.Forms.LogicalImm.masks ⟨1, 1, 0, 0, 2, 8⟩).get (by decide +kernel)).1 =
            BitVec.ofNat (IsaWitness.Forms.Impl.Forms.LogicalImm.width ⟨1, 1, 0, 0, 2, 8⟩) 1 := by
          decide +kernel
        rw [hmask]
        change Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 2 1#64 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) 64 = _
        rw [maskX _ 2 1#64 (by decide), gprVec_projRegs_bv s 2 2 (by decide) rfl, h2]
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]; exact hval
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
          word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha.2.1,
          word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha.2.2.1,
          word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha.2.2.2⟩
    | 2, _ => -- ldr x10, [x1, #0]
      refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 0, 1, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide) ?_
      intro s _ cur ⟨hb, h8, h9, h12, hr2, hr3, ha⟩
      refine ⟨a.d0, cmov_loadView (k := 0) (by decide) cur hcont hnr hb.x1 hb.aRead (by simpa using ha.1), ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.1
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.2.1
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha.2.2.2
    | 3, _ => -- neg x11, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h9, h12, h10, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := subShift cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 31, 11⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨11, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), negX_val _ 8 11 (by decide)]
        rw [gprVec_projRegs_bv s 8 8 (by decide) rfl, h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 4, _ => -- sub x8, x8, #1
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, h12, h10, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := subGpr cur.ready (cur.guard hcont hnr) ⟨1, 8, 8, 1, 0⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), subImmX_val s 8 8 1 8 (by decide) rfl, h8]; rfl
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 5, _ => -- and x9, x9, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, h12, h10, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 8, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 8 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h9, h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 6, _ => -- and x10, x10, x11
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, h12, h10, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 10, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨10, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 11, 0, 10, 10⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 11 10 10 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 10 10 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h10, h11]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 7, _ => -- orr x9, x10, x9
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, h12, h10, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 9, 0, 10, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1, 0, 9, 0, 10, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [orrX_val _ 9 10 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 10 10 (by decide) rfl, gprVec_projRegs_bv s 9 9 (by decide) rfl, h10, h9]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 8, _ => -- and x10, x12, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, h12, hr2, hr3, ha1, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 12, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨10, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 8, 0, 12, 10⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 8 12 10 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 12 12 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h12, h8]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 9, _ => -- str x9, [x0, #0]
      refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 0, 0, 9⟩
        (by decide +kernel) (by decide +kernel) ?_
      intro s _ cur ⟨hb, h8, h11, h9, h10, hr2, hr3, ha1, ha2, ha3⟩
      have hva : storeVAB (⟨1, 0, 0, 9⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 0, 0, 9⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 0) := by
        change s.regs.gpr[0] + BitVec.ofNat 64 (8 * 0) = _; rw [hb.x0]
      have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 0, 0, 9⟩) (⟨1, 0, 0, 9⟩ : StrImmU.Fields).Rt s.regs) =
          cmovLimb r.d0 a.d0 flag := by
        change s.regs.gpr[9] = _; exact h9
      rw [hva]
      refine ⟨cmov_writeGuard (k := 0) (by decide) cur hcont hnr hb.rWrite,
        fun q hq => hb.rWrite.inW8 (k := 0) (by decide) hq, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_str (k := 0) (by decide) rt hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, h8]
      · rw [rt.gpr, h11]
      · rw [rt.gpr, h10]
      · rw [← hdata]; have h0 := word64At_of_writePost rt; have hz : rPtr + BitVec.ofNat 64 (8 * 0) = rPtr := BitVec.add_zero rPtr; rw [hz] at h0; exact h0
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_ne_limb hrLow (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide)) hr2
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_ne_limb hrLow (k₁ := 0) (k₂ := 3) (by decide) (by decide) (by decide)) hr3
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 0) (k₂ := 1) (by decide) (by decide) (by decide)) ha1
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 0) (k₂ := 2) (by decide) (by decide) (by decide)) ha2
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 0) (k₂ := 3) (by decide) (by decide) (by decide)) ha3
    | 10, _ => -- ldr x9, [x1, #8]
      refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 1, 1, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide) ?_
      intro s _ cur ⟨hb, h8, h11, h10, ho0, hr2, hr3, ha1, ha2, ha3⟩
      refine ⟨a.d1, cmov_loadView (k := 1) (by decide) cur hcont hnr hb.x1 hb.aRead ha1, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h10]
      · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
      · exact word64At_frame_of_noWrite rt.frame (by omega) ho0
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha3
    | 11, _ => -- and x9, x9, x11
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h9, ho0, hr2, hr3, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 11, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 11 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h9, h11]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 12, _ => -- orr x9, x9, x10
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h9, ho0, hr2, hr3, ha2, ha3⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 10, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1, 0, 10, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [orrX_val _ 10 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 10 10 (by decide) rfl, h9, h10]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 13, _ => -- ldp x10, x12, [x0, #16]
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 12, 0, 10⟩ ?_
      intro s _ cur ⟨hb, h8, h11, h9, ho0, hr2, hr3, ha2, ha3⟩
      refine ⟨r.d2, r.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
        hnr, formAvoidsOkPL_append_left hcont.av, cur.bt, by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 12, 0, 10⟩ : LdpOffset.Fields).Rn s.regs + LdpOffset.offset ⟨1, 2, 12, 0, 10⟩ = rPtr + 16#64 := by
          change s.regs.gpr[0] + 16#64 = rPtr + 16#64; rw [hb.x0]
        rw [hbase]
        have hr3' : Word64At s (rPtr + 16#64 + 8#64) r.d3 := by
          simpa [BitVec.add_assoc] using hr3
        refine ldpView_of_word64At cur.sep hr2 hr3' ?_ (by have := hb.rRead.low; simp [BitVec.toNat_add]; omega)
        intro j hj
        have h1 := hb.rRead.normal (16 + j) (by omega)
        simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
      · intro t rt hw
        have hrLow := hb.rRead.low; have haLow := hb.aRead.low
        refine ⟨hb.of_ldp rt hw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), setIfInBounds_ne _ (by omega) (by decide), h8]
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), setIfInBounds_ne _ (by omega) (by decide), h11]
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), setIfInBounds_ne _ (by omega) (by decide), h9]
        · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
        · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
        · exact word64At_frame_of_noWrite rt.frame (by omega) ho0
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha2
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha3
    | 14, _ => -- str x9, [x0, #8]
      refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 1, 0, 9⟩
        (by decide +kernel) (by decide +kernel) ?_
      intro s _ cur ⟨hb, h8, h11, h9, h10, h12, ho0, ha2, ha3⟩
      have hva : storeVAB (⟨1, 1, 0, 9⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 1, 0, 9⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 1) := by
        change s.regs.gpr[0] + BitVec.ofNat 64 (8 * 1) = _; rw [hb.x0]
      have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 1, 0, 9⟩) (⟨1, 1, 0, 9⟩ : StrImmU.Fields).Rt s.regs) =
          cmovLimb r.d1 a.d1 flag := by
        change s.regs.gpr[9] = _; exact h9
      rw [hva]
      refine ⟨cmov_writeGuard (k := 1) (by decide) cur hcont hnr hb.rWrite,
        fun q hq => hb.rWrite.inW8 (k := 1) (by decide) hq, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_str (k := 1) (by decide) rt hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, h8]
      · rw [rt.gpr, h11]
      · rw [rt.gpr, h10]
      · rw [rt.gpr, h12]
      · exact word64At_frame_of_writePost rt (by omega)
          (by simpa using disjoint_foot8_of_ne_limb hrLow (k₁ := 1) (k₂ := 0) (by decide) (by decide) (by decide)) ho0
      · rw [← hdata]; exact word64At_of_writePost rt
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide)) ha2
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 1) (k₂ := 3) (by decide) (by decide) (by decide)) ha3
    | 15, _ => -- ldr x9, [x1, #16]
      refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 2, 1, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide) ?_
      intro s _ cur ⟨hb, h8, h11, h10, h12, ho0, ho1, ha2, ha3⟩
      refine ⟨a.d2, cmov_loadView (k := 2) (by decide) cur hcont hnr hb.x1 hb.aRead ha2, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h10]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
      · exact word64At_frame_of_noWrite rt.frame (by omega) ho0
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ha3
    | 16, _ => -- and x10, x10, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h12, h9, ho0, ho1, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 10, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨10, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 8, 0, 10, 10⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 8 10 10 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 10 10 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h10, h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 17, _ => -- and x8, x12, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h12, h9, ho0, ho1, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 12, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 8, 0, 12, 8⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 8 12 8 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 12 12 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h12, h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h9]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 18, _ => -- and x9, x9, x11
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h9, ho0, ho1, ha3⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 11, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 11 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h9, h11]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 19, _ => -- orr x9, x9, x10
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h10, h9, ho0, ho1, ha3⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 10, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1, 0, 10, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [orrX_val _ 10 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 10 10 (by decide) rfl, h9, h10]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ha3
    | 20, _ => -- str x9, [x0, #16]
      refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 2, 0, 9⟩
        (by decide +kernel) (by decide +kernel) ?_
      intro s _ cur ⟨hb, h8, h11, h9, ho0, ho1, ha3⟩
      have hva : storeVAB (⟨1, 2, 0, 9⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 2, 0, 9⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 2) := by
        change s.regs.gpr[0] + BitVec.ofNat 64 (8 * 2) = _; rw [hb.x0]
      have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 2, 0, 9⟩) (⟨1, 2, 0, 9⟩ : StrImmU.Fields).Rt s.regs) =
          cmovLimb r.d2 a.d2 flag := by
        change s.regs.gpr[9] = _; exact h9
      rw [hva]
      refine ⟨cmov_writeGuard (k := 2) (by decide) cur hcont hnr hb.rWrite,
        fun q hq => hb.rWrite.inW8 (k := 2) (by decide) hq, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low; have haLow := hb.aRead.low
      refine ⟨hb.of_str (k := 2) (by decide) rt hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, h8]
      · rw [rt.gpr, h11]
      · exact word64At_frame_of_writePost rt (by omega)
          (by simpa using disjoint_foot8_of_ne_limb hrLow (k₁ := 2) (k₂ := 0) (by decide) (by decide) (by decide)) ho0
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_ne_limb hrLow (k₁ := 2) (k₂ := 1) (by decide) (by decide) (by decide)) ho1
      · rw [← hdata]; exact word64At_of_writePost rt
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_alias hrLow haLow halias (k₁ := 2) (k₂ := 3) (by decide) (by decide) (by decide)) ha3
    | 21, _ => -- ldr x9, [x1, #24]
      refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 3, 1, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide) ?_
      intro s _ cur ⟨hb, h8, h11, ho0, ho1, ho2, ha3⟩
      refine ⟨a.d3, cmov_loadView (k := 3) (by decide) cur hcont hnr hb.x1 hb.aRead ha3, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low
      refine ⟨hb.of_ldr rt hw (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.gpr, setIfInBounds_ne _ (by omega) (by decide), h11]
      · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
      · exact word64At_frame_of_noWrite rt.frame (by omega) ho0
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) ho2
    | 22, _ => -- and x9, x9, x11
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h11, h9, ho0, ho1, ho2⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 9, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, 11, 0, 9, 9⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [andX_val _ 11 9 9 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h9, h11]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho2
    | 23, _ => -- orr x8, x9, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h9, ho0, ho1, ho2⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 9, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide) (by decide),
        ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; change (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1, 0, 8, 0, 9, 8⟩)
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))).1 = _
        rw [orrX_val _ 8 9 8 (by decide) (by decide)]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h9, h8]
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho2
    | 24, _ => -- str x8, [x0, #24]
      refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 3, 0, 8⟩
        (by decide +kernel) (by decide +kernel) ?_
      intro s _ cur ⟨hb, h8, ho0, ho1, ho2⟩
      have hva : storeVAB (⟨1, 3, 0, 8⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 3, 0, 8⟩) s.regs = rPtr + BitVec.ofNat 64 (8 * 3) := by
        change s.regs.gpr[0] + BitVec.ofNat 64 (8 * 3) = _; rw [hb.x0]
      have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 3, 0, 8⟩) (⟨1, 3, 0, 8⟩ : StrImmU.Fields).Rt s.regs) =
          cmovLimb r.d3 a.d3 flag := by
        change s.regs.gpr[8] = _; exact h8
      rw [hva]
      refine ⟨cmov_writeGuard (k := 3) (by decide) cur hcont hnr hb.rWrite,
        fun q hq => hb.rWrite.inW8 (k := 3) (by decide) hq, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low
      refine ⟨hb.of_str (k := 3) (by decide) rt hw, ?_, ?_, ?_, ?_⟩
      · exact word64At_frame_of_writePost rt (by omega)
          (by simpa using disjoint_foot8_of_ne_limb hrLow (k₁ := 3) (k₂ := 0) (by decide) (by decide) (by decide)) ho0
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_ne_limb hrLow (k₁ := 3) (k₂ := 1) (by decide) (by decide) (by decide)) ho1
      · exact word64At_frame_of_writePost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot8_of_ne_limb hrLow (k₁ := 3) (k₂ := 2) (by decide) (by decide) (by decide)) ho2
      · change Word64At t (rPtr + BitVec.ofNat 64 (8 * 3)) (cmovLimb r.d3 a.d3 flag); rw [← hdata]; exact word64At_of_writePost rt
    | _ + 25, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
