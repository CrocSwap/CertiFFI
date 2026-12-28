/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejToAffineBlocks

/-!
# Binary→Math Functional Proof: `ct_gej_to_affine` (35 words)

Proves that the compiled AArch64 code of `ct_gej_to_affine` (`CtGejToAffineBlocks.block0..block8`,
8 linked `bl` sites to `FeCallees` (`isZero`, `inv`, `sqr`, `mul`×3, `norm`×2), and `ret` at
index 34) computes the affine point `r : GeVal` with `r.toAffPt = a.toJacPt.toAff`,
`GeCanonical r`, `CalleeSavedEq`, and full memory framing outside `rPtr` (72B) and the
128-byte stack frame + FE callee scratch.

Standard 3 axioms only.
-/

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejToAffine
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejToAffineBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Entry Precondition, Linked Sites, & 128-Byte Frame Invariant -/

/-- Linked `bl` call sites of `ct_gej_to_affine`. -/
structure GejToAffineSites (E : Env) (base : BitVec 64) (addrs : FeAddrs) where
  bl7  : BlSite E (pcAt base 7) addrs.isZero
  bl11 : BlSite E (pcAt base 11) addrs.inv
  bl14 : BlSite E (pcAt base 14) addrs.sqr
  bl18 : BlSite E (pcAt base 18) addrs.mul
  bl22 : BlSite E (pcAt base 22) addrs.mul
  bl26 : BlSite E (pcAt base 26) addrs.mul
  bl28 : BlSite E (pcAt base 28) addrs.norm
  bl30 : BlSite E (pcAt base 30) addrs.norm

/-- Saved callee-save slots in the 128-byte `ct_gej_to_affine` stack frame `[sp0 - 128, sp0)`:
`[sp0 - 32, sp0 - 16)` holds `(x29, x30)` and `[sp0 - 16, sp0)` holds `(x20, x19)`. -/
def AffFrame128Saved (s : State) (sp0 x29 x30 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 32#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 16#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

/-- Maximum FE callee stack depth across the 5 FE callees called by `ct_gej_to_affine`. -/
def gejToAffineFeStack (stacks : FeStacks) : Nat :=
  max stacks.isZero (max stacks.inv (max stacks.sqr (max stacks.mul stacks.norm)))

/-- Total-correctness entry precondition for `ct_gej_to_affine` (`128 + gejToAffineFeStack` bytes). -/
structure GejToAffinePre (E : Env) (stacks : FeStacks) (pres : FePres)
    (rPtr aPtr : BitVec 64) (s₀ : State) : Prop where
  sp128Align : ((s₀.regs.SP_EL0 - 128#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 128#64) 16) = false
  spGe128 : 128 ≤ s₀.regs.SP_EL0.toNat
  spLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wr1 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 16#64) 16
  al1 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 16#64) 8 = true
  wr4 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 32#64) 16
  al4 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 32#64) 8 = true
  frameNormal : ∀ j < 32,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 32#64 + BitVec.ofNat 64 j)
  rLow : rPtr.toNat + 72 ≤ 2 ^ 55
  aLow : aPtr.toNat + 96 ≤ 2 ^ 55
  rInfWr : WriteOK E s₀ (rPtr + 64#64) 8
  rInfAl : Mem.Store.isAligned (rPtr + 64#64) 8 = true
  rDisjA : DisjointRange rPtr 72 aPtr 96
  rDisjFrame : DisjointRange rPtr 72 (s₀.regs.SP_EL0 - 128#64) 128
  aDisjFrame : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 128#64) 128
  rDisjScratch : ∀ d ≤ gejToAffineFeStack stacks,
    DisjointRange rPtr 72 (s₀.regs.SP_EL0 - 128#64 - BitVec.ofNat 64 d) d
  aDisjScratch : ∀ d ≤ gejToAffineFeStack stacks,
    DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 128#64 - BitVec.ofNat 64 d) d
  frameDisjScratch : ∀ d ≤ gejToAffineFeStack stacks,
    DisjointRange (s₀.regs.SP_EL0 - 128#64) 128 (s₀.regs.SP_EL0 - 128#64 - BitVec.ofNat 64 d) d
  fePreCalls : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64 →
    pres.isZero (aPtr + 64#64) s ∧
    pres.inv (s₀.regs.SP_EL0 - 64#64) (aPtr + 64#64) s ∧
    pres.sqr (s₀.regs.SP_EL0 - 96#64) (s₀.regs.SP_EL0 - 64#64) s ∧
    pres.mul (s₀.regs.SP_EL0 - 128#64) (s₀.regs.SP_EL0 - 96#64) (s₀.regs.SP_EL0 - 64#64) s ∧
    pres.mul rPtr aPtr (s₀.regs.SP_EL0 - 96#64) s ∧
    pres.mul (rPtr + 32#64) (aPtr + 32#64) (s₀.regs.SP_EL0 - 128#64) s ∧
    pres.norm rPtr s ∧
    pres.norm (rPtr + 32#64) s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 128#64) 128 va →
    InStackScratch s₀.regs.SP_EL0 (128 + gejToAffineFeStack stacks) va
  scratchSplit : ∀ d ≤ gejToAffineFeStack stacks, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 128#64) d va →
    InStackScratch s₀.regs.SP_EL0 (128 + gejToAffineFeStack stacks) va

private theorem aff_stpOff_112 : LoadStore.StpOffset.offset (⟨1, 14, 19, 31, 20⟩) = 112#64 := by decide
private theorem aff_stpOff_96  : LoadStore.StpOffset.offset (⟨1, 12, 30, 31, 29⟩) = 96#64 := by decide
private theorem aff_ldpOff_112 : LoadStore.LdpOffset.offset (⟨1, 14, 19, 31, 20⟩) = 112#64 := by decide
private theorem aff_ldpOff_96  : LoadStore.LdpOffset.offset (⟨1, 12, 30, 31, 29⟩) = 96#64 := by decide
private theorem aff_strU_off_64 : LoadStore.StrImmU.offset (⟨1, 8, 20, 0⟩) = 64#64 := by decide
private theorem aff_strU_dbytes_8 :
    IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 8, 20, 0⟩)) = 8 := by decide
private theorem bv_sub128_add32 (sp : BitVec 64) : sp - 128#64 + 32#64 = sp - 96#64 := by bv_omega
private theorem bv_sub128_add64 (sp : BitVec 64) : sp - 128#64 + 64#64 = sp - 64#64 := by bv_omega
private theorem bv_sub128_add96 (sp : BitVec 64) : sp - 128#64 + 96#64 = sp - 32#64 := by bv_omega
private theorem bv_sub32_add16  (sp : BitVec 64) : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
private theorem aff_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Opaque Per-Block Summaries (`block0`..`block8 + ret`) -/

private theorem aff_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : GejToAffinePre E stacks pres rPtr aPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) :
    Contract E (pcAt base 0) (pcAt base 7) (fun s => s = s₀)
      (fun s1 =>
        Walks (seeReset s₀) (seeReset s1) ∧
        s1.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64 ∧
        gprAt s1 0 = aPtr + 64#64 ∧
        gprAt s1 19 = aPtr ∧ gprAt s1 20 = rPtr ∧ gprAt s1 29 = s₀.regs.SP_EL0 - 32#64 ∧
        (∀ i, 21 ≤ i → i ≤ 28 → gprAt s1 i = gprAt s₀ i) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 32#64) 32 q) s₀ s1 ∧
        AffFrame128Saved s1 s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 20) (gprAt s₀ 19)) := by
  intro s hAt hsEq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hSt0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 128#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 128]; rfl
  have hsp1_align : stackOK (b0_sp_1 base g0 sp0 none V0) 31#5 := by
    intro _; rw [hsp1_eq]; exact hPre.sp128Align
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨?_, ?_, hsp1_align, ?_, ?_, hsp1_align⟩
    · rw [baseOf_sp, aff_stpOff_112, hsp1_eq, show sp0 - 128#64 + 112#64 = sp0 - 16#64 by bv_omega]; exact hPre.wr1
    · rw [baseOf_sp, aff_stpOff_112, hsp1_eq, show sp0 - 128#64 + 112#64 = sp0 - 16#64 by bv_omega]; exact hPre.al1
    · rw [baseOf_sp, aff_stpOff_96, hsp1_eq, show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega]; exact hPre.wr4
    · rw [baseOf_sp, aff_stpOff_96, hsp1_eq, show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega]; exact hPre.al4
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hSt0
  dsimp only [atSnap, block0_out] at hSt1
  have hspGe : 128 ≤ sp0.toNat := hPre.spGe128
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub32 : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hsub16 : (sp0 - 16#64).toNat = sp0.toNat - 16 := sp_sub_toNat (by omega)
  have h3_20 : (b0_g_3 base g0 sp0 none V0)[20] = rPtr := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g0 0 20 (by decide)]; exact hg0'
  have h3_1 : (b0_g_3 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
  have h4_0 : (b0_g_4 base g0 sp0 none V0)[0] = aPtr + 64#64 := by
    unfold b0_g_4; generalize hg3 : b0_g_3 base g0 sp0 none V0 = g3; rw [hg3] at h3_1
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 3) _ g3 0 1 64 (by decide)]
    exact congrArg (· + 64#64) h3_1
  have h4_1 : (b0_g_4 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_1]
  have h6_29 : (b0_g_6 base g0 sp0 none V0)[29] = sp0 - 32#64 := by
    unfold b0_g_6
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 5) _ _ 29 96, hsp1_eq]
    bv_omega
  have h6_1 : (b0_g_6 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_1]
  have h7_19 : (b0_g_7 base g0 sp0 none V0)[19] = aPtr := by
    unfold b0_g_7; generalize hg6 : b0_g_6 base g0 sp0 none V0 = g6; rw [hg6] at h6_1
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g6 1 19 (by decide)]; exact h6_1
  refine ⟨n0, s1, r0, hAt1, hSt1.1, hSt1.2.2.1.trans hsp1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_0]
  · rw [gprAt_of_atState hSt1 (by decide)]; exact h7_19
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_20]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h6_29]
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 1, 0, 31, 19⟩).Rd.toNat = 19 by decide]; omega)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 20⟩).Rd.toNat = 20 by decide]; omega)]
  · intro q ⟨hu, hq⟩
    rw [el0ReadByte_of_atState hSt1 hu, el0ReadByte_of_atState hSt0 hu]
    change ¬ InRange (sp0 - 32#64) 32 q at hq
    have hq4 : ¬ InRange (sp0 - 32#64) 16 q := fun ⟨j, hj, h⟩ => hq ⟨j, by omega, h⟩
    have hq1 : ¬ InRange (sp0 - 16#64) 16 q := fun ⟨j, hj, h⟩ =>
      hq ⟨16 + j, by omega, h.trans (bv_sub_add sp0 (frame := 32) (show sp0 - 32#64 + 16#64 = sp0 - 16#64 by bv_omega) j)⟩
    unfold b0_V_5 b0_V_2
    rw [baseOf_sp, baseOf_sp, aff_stpOff_96, aff_stpOff_112, hsp1_eq,
        show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega,
        show sp0 - 128#64 + 112#64 = sp0 - 16#64 by bv_omega,
        patch_outside hq4, patch_outside hq1]
  · refine ⟨?_, ?_⟩
    · intro j hj
      have hu : Untagged (sp0 - 32#64 + BitVec.ofNat 64 j) :=
        untagged_of_inRange (base := sp0 - 32#64) (n := 32) (by rw [hsub32]; omega) ⟨j, by omega, rfl⟩
      rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
      unfold b0_V_5
      rw [baseOf_sp, aff_stpOff_96, hsp1_eq, show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega,
          patch_inside hj (by decide), storeData_64_onGpr _ 29#5 (by decide),
          storeData_64_onGpr _ 30#5 (by decide), stpLE_eq_pair16]
      have hg4_29 : (b0_g_4 base g0 sp0 none V0)[(29#5).toNat] = g0[29] := by
        unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
        unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
      have hg4_30 : (b0_g_4 base g0 sp0 none V0)[(30#5).toNat] = g0[30] := by
        unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
        unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
      rw [hg4_29, hg4_30]; rfl
    · intro j hj
      have hu : Untagged (sp0 - 16#64 + BitVec.ofNat 64 j) :=
        untagged_of_inRange (base := sp0 - 16#64) (n := 16) (by rw [hsub16]; omega) ⟨j, by omega, rfl⟩
      rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
      have hq4 : ¬ InRange (sp0 - 32#64) 16 (sp0 - 16#64 + BitVec.ofNat 64 j) := by
        intro ⟨k, hk, heq⟩; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; rw [hsub32, hsub16] at this; omega
      unfold b0_V_5 b0_V_2
      rw [baseOf_sp, baseOf_sp, aff_stpOff_96, aff_stpOff_112, hsp1_eq,
          show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega,
          show sp0 - 128#64 + 112#64 = sp0 - 16#64 by bv_omega,
          patch_outside hq4, patch_inside hj (by decide),
          storeData_64_onGpr g0 20#5 (by decide), storeData_64_onGpr g0 19#5 (by decide), stpLE_eq_pair16]
      rfl

private theorem aff_b1_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr infVal : BitVec 64} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (s₀ s2 : State)
    (hPre : GejToAffinePre E stacks pres rPtr aPtr s₀)
    (hW2 : Walks (seeReset s₀) (seeReset s2))
    (h0 : gprAt s2 0 = infVal) (h19 : gprAt s2 19 = aPtr)
    (h20 : gprAt s2 20 = rPtr) (h29 : gprAt s2 29 = s₀.regs.SP_EL0 - 32#64) :
    Contract E (pcAt base 8) (pcAt base 11) (fun s => s = s2)
      (fun s3 =>
        Walks (seeReset s₀) (seeReset s3) ∧
        s3.regs.SP_EL0 = s2.regs.SP_EL0 ∧
        Word64At s3 (rPtr + 64#64) infVal ∧
        gprAt s3 0 = s₀.regs.SP_EL0 - 64#64 ∧ gprAt s3 1 = aPtr + 64#64 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt s3 i = gprAt s2 i) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (rPtr + 64#64) 8 q) s2 s3) := by
  intro s hAt hsEq; subst s
  let g2 := s2.regs.gpr; let sp2 := s2.regs.SP_EL0; let V2 := el0ReadByte? (seeReset s2)
  have hSt2 : atState s₀ g2 sp2 none V2 s2 := atState_of_walk hW2
  have hg0 : g2[0] = infVal := by rw [← gprAt_eq_getElem (by decide)]; exact h0
  have hg19 : g2[19] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h19
  have hg20 : g2[20] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  have hg29 : g2[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact h29
  have hbase20 : baseOf g2 sp2 20#5 = rPtr := by rw [baseOf_gpr _ _ 20#5 (by decide)]; exact hg20
  have hOk1 : Block1Ok E s₀ base g2 sp2 none V2 := by
    refine ⟨?_, ?_⟩
    · rw [hbase20, aff_strU_off_64, aff_strU_dbytes_8]; exact hPre.rInfWr
    · rw [hbase20, aff_strU_off_64, aff_strU_dbytes_8]; exact hPre.rInfAl
  obtain ⟨n1, s3, r1, hAt3, hSt3⟩ := block1 E good det s₀ base g2 sp2 none V2 hCode hOk1 s2 hAt hSt2
  dsimp only [atSnap, block1_out] at hSt3
  have h10_0 : (b1_g_10 base g2 sp2 none V2)[0] = s₀.regs.SP_EL0 - 64#64 := by
    unfold b1_g_10
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 9) sp2 g2 0 29 32 (by decide)]
    have h29' : g2[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29']; bv_omega
  have h10_19 : (b1_g_10 base g2 sp2 none V2)[19] = aPtr := by
    unfold b1_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h11_1 : (b1_g_11 base g2 sp2 none V2)[1] = aPtr + 64#64 := by
    unfold b1_g_11; generalize hg10 : b1_g_10 base g2 sp2 none V2 = g10; rw [hg10] at h10_19
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 10) sp2 g10 1 19 64 (by decide)]
    exact congrArg (· + 64#64) h10_19
  have hR64Low : (rPtr + 64#64).toNat + 8 ≤ 2 ^ 55 := by
    have := hPre.rLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨n1, s3, r1, hAt3, hSt3.1, hSt3.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hu : Untagged (rPtr + 64#64 + BitVec.ofNat 64 j) := untagged_of_inRange hR64Low ⟨j, hj, rfl⟩
    rw [el0ReadByte_of_atState hSt3 hu]
    unfold b1_V_9; rw [hbase20, aff_strU_off_64, aff_strU_dbytes_8, patch_inside hj (by decide)]
    change some ((Sail.BitVec.castWidth (m := 64) (IsaWitness.Forms.Impl.LdstKit.storeData 64 0#5 (IsaWitness.Release.Export.KitL1.onGpr g2))).extractLsb' (8 * j) 8) = _
    rw [storeData_64_onGpr g2 0#5 (by decide)]
    have hg0' : g2[(0#5).toNat] = infVal := hg0
    rw [hg0']; rfl
  · rw [gprAt_of_atState hSt3 (by decide)]; unfold b1_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h10_0]
  · rw [gprAt_of_atState hSt3 (by decide)]; exact h11_1
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt3 hi, gprAt_eq_getElem hi]
    unfold b1_g_11; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_10; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q ⟨hu, hq⟩
    rw [el0ReadByte_of_atState hSt3 hu, el0ReadByte_of_atState hSt2 hu]
    unfold b1_V_9; rw [hbase20, aff_strU_off_64, aff_strU_dbytes_8, patch_outside hq]

private theorem aff_b2_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base : BitVec 64} (hCode : CodeAt E base) (s₀ s4 : State)
    (hW4 : Walks (seeReset s₀) (seeReset s4))
    (hsp4 : s4.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (h29 : gprAt s4 29 = s₀.regs.SP_EL0 - 32#64) :
    Contract E (pcAt base 12) (pcAt base 14) (fun s => s = s4)
      (fun s5 =>
        Walks (seeReset s₀) (seeReset s5) ∧ s5.regs.SP_EL0 = s4.regs.SP_EL0 ∧
        gprAt s5 0 = s₀.regs.SP_EL0 - 96#64 ∧ gprAt s5 1 = s₀.regs.SP_EL0 - 64#64 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt s5 i = gprAt s4 i) ∧
        MemAgreeOn (fun q => Untagged q) s4 s5) := by
  intro s hAt hsEq; subst s
  let g4 := s4.regs.gpr; let sp4 := s4.regs.SP_EL0; let V4 := el0ReadByte? (seeReset s4)
  have hSt4 : atState s₀ g4 sp4 none V4 s4 := atState_of_walk hW4
  have hg29 : g4[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact h29
  obtain ⟨n2, s5, r2, hAt5, hSt5⟩ := block2 E good det s₀ base g4 sp4 none V4 hCode ⟨trivial⟩ s4 hAt hSt4
  dsimp only [atSnap, block2_out] at hSt5
  have h13_0 : (b2_g_13 base g4 sp4 none V4)[0] = s₀.regs.SP_EL0 - 96#64 := by
    unfold b2_g_13; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 12) sp4 g4 0 32]
    dsimp only [sp4]; rw [hsp4]; bv_omega
  have h13_29 : (b2_g_13 base g4 sp4 none V4)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b2_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n2, s5, r2, hAt5, hSt5.1, hSt5.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt5 (by decide)]; unfold b2_g_14; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h13_0]
  · rw [gprAt_of_atState hSt5 (by decide)]; unfold b2_g_14; generalize hg13 : b2_g_13 base g4 sp4 none V4 = g13; rw [hg13] at h13_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 13) sp4 g13 1 29 32 (by decide)]
    have h29' : g13[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h13_29
    rw [h29']; bv_omega
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt5 hi, gprAt_eq_getElem hi]
    unfold b2_g_14; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b2_g_13; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt5 hu, el0ReadByte_of_atState hSt4 hu]

private theorem aff_b3_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base : BitVec 64} (hCode : CodeAt E base) (s₀ s6 : State)
    (hW6 : Walks (seeReset s₀) (seeReset s6))
    (hsp6 : s6.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (h29 : gprAt s6 29 = s₀.regs.SP_EL0 - 32#64) :
    Contract E (pcAt base 15) (pcAt base 18) (fun s => s = s6)
      (fun s7 =>
        Walks (seeReset s₀) (seeReset s7) ∧ s7.regs.SP_EL0 = s6.regs.SP_EL0 ∧
        gprAt s7 0 = s₀.regs.SP_EL0 - 128#64 ∧ gprAt s7 1 = s₀.regs.SP_EL0 - 96#64 ∧
        gprAt s7 2 = s₀.regs.SP_EL0 - 64#64 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt s7 i = gprAt s6 i) ∧
        MemAgreeOn (fun q => Untagged q) s6 s7) := by
  intro s hAt hsEq; subst s
  let g6 := s6.regs.gpr; let sp6 := s6.regs.SP_EL0; let V6 := el0ReadByte? (seeReset s6)
  have hSt6 : atState s₀ g6 sp6 none V6 s6 := atState_of_walk hW6
  have hg29 : g6[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact h29
  obtain ⟨n3, s7, r3, hAt7, hSt7⟩ := block3 E good det s₀ base g6 sp6 none V6 hCode ⟨trivial⟩ s6 hAt hSt6
  dsimp only [atSnap, block3_out] at hSt7
  have h16_0 : (b3_g_16 base g6 sp6 none V6)[0] = s₀.regs.SP_EL0 - 128#64 := by
    unfold b3_g_16; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 15) sp6 g6 0 0]
    dsimp only [sp6]; rw [hsp6]; bv_omega
  have h17_1 : (b3_g_17 base g6 sp6 none V6)[1] = s₀.regs.SP_EL0 - 96#64 := by
    unfold b3_g_17; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 16) sp6 _ 1 32]
    dsimp only [sp6]; rw [hsp6]; bv_omega
  have h17_29 : (b3_g_17 base g6 sp6 none V6)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b3_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n3, s7, r3, hAt7, hSt7.1, hSt7.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt7 (by decide)]
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h16_0]
  · rw [gprAt_of_atState hSt7 (by decide)]
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h17_1]
  · rw [gprAt_of_atState hSt7 (by decide)]; unfold b3_g_18
    generalize hg17 : b3_g_17 base g6 sp6 none V6 = g17; rw [hg17] at h17_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 17) sp6 g17 2 29 32 (by decide)]
    have h29' : g17[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h17_29
    rw [h29']; bv_omega
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt7 hi, gprAt_eq_getElem hi]
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_17; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_16; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt7 hu, el0ReadByte_of_atState hSt6 hu]

private theorem aff_b4_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} (hCode : CodeAt E base) (s₀ s8 : State)
    (hW8 : Walks (seeReset s₀) (seeReset s8))
    (hsp8 : s8.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (h19 : gprAt s8 19 = aPtr) (h20 : gprAt s8 20 = rPtr) :
    Contract E (pcAt base 19) (pcAt base 22) (fun s => s = s8)
      (fun s9 =>
        Walks (seeReset s₀) (seeReset s9) ∧ s9.regs.SP_EL0 = s8.regs.SP_EL0 ∧
        gprAt s9 0 = rPtr ∧ gprAt s9 1 = aPtr ∧ gprAt s9 2 = s₀.regs.SP_EL0 - 96#64 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt s9 i = gprAt s8 i) ∧
        MemAgreeOn (fun q => Untagged q) s8 s9) := by
  intro s hAt hsEq; subst s
  let g8 := s8.regs.gpr; let sp8 := s8.regs.SP_EL0; let V8 := el0ReadByte? (seeReset s8)
  have hSt8 : atState s₀ g8 sp8 none V8 s8 := atState_of_walk hW8
  have hg19 : g8[19] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h19
  have hg20 : g8[20] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  obtain ⟨n4, s9, r4, hAt9, hSt9⟩ := block4 E good det s₀ base g8 sp8 none V8 hCode ⟨trivial⟩ s8 hAt hSt8
  dsimp only [atSnap, block4_out] at hSt9
  have h20_2 : (b4_g_20 base g8 sp8 none V8)[2] = s₀.regs.SP_EL0 - 96#64 := by
    unfold b4_g_20; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 19) sp8 g8 2 32]
    dsimp only [sp8]; rw [hsp8]; bv_omega
  have h20_20 : (b4_g_20 base g8 sp8 none V8)[20] = rPtr := by
    unfold b4_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  have h21_0 : (b4_g_21 base g8 sp8 none V8)[0] = rPtr := by
    unfold b4_g_21; generalize hg20' : b4_g_20 base g8 sp8 none V8 = g20; rw [hg20'] at h20_20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g20 20 0 (by decide)]; exact h20_20
  have h21_19 : (b4_g_21 base g8 sp8 none V8)[19] = aPtr := by
    unfold b4_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  refine ⟨n4, s9, r4, hAt9, hSt9.1, hSt9.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt9 (by decide)]; unfold b4_g_22; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h21_0]
  · rw [gprAt_of_atState hSt9 (by decide)]; unfold b4_g_22
    generalize hg21 : b4_g_21 base g8 sp8 none V8 = g21; rw [hg21] at h21_19
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g21 19 1 (by decide)]; exact h21_19
  · rw [gprAt_of_atState hSt9 (by decide)]
    unfold b4_g_22; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h20_2]
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt9 hi, gprAt_eq_getElem hi]
    unfold b4_g_22; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 19, 0, 31, 1⟩).Rd.toNat = 1 by decide]; omega)]
    unfold b4_g_21; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 20, 0, 31, 0⟩).Rd.toNat = 0 by decide]; omega)]
    unfold b4_g_20; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt9 hu, el0ReadByte_of_atState hSt8 hu]

private theorem aff_b5_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} (hCode : CodeAt E base) (s₀ s10 : State)
    (hW10 : Walks (seeReset s₀) (seeReset s10))
    (hsp10 : s10.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (h19 : gprAt s10 19 = aPtr) (h20 : gprAt s10 20 = rPtr) :
    Contract E (pcAt base 23) (pcAt base 26) (fun s => s = s10)
      (fun s11 =>
        Walks (seeReset s₀) (seeReset s11) ∧ s11.regs.SP_EL0 = s10.regs.SP_EL0 ∧
        gprAt s11 0 = rPtr + 32#64 ∧ gprAt s11 1 = aPtr + 32#64 ∧
        gprAt s11 2 = s₀.regs.SP_EL0 - 128#64 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt s11 i = gprAt s10 i) ∧
        MemAgreeOn (fun q => Untagged q) s10 s11) := by
  intro s hAt hsEq; subst s
  let g10 := s10.regs.gpr; let sp10 := s10.regs.SP_EL0; let V10 := el0ReadByte? (seeReset s10)
  have hSt10 : atState s₀ g10 sp10 none V10 s10 := atState_of_walk hW10
  have hg19 : g10[19] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h19
  have hg20 : g10[20] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  obtain ⟨n5, s11, r5, hAt11, hSt11⟩ := block5 E good det s₀ base g10 sp10 none V10 hCode ⟨trivial⟩ s10 hAt hSt10
  dsimp only [atSnap, block5_out] at hSt11
  have h24_0 : (b5_g_24 base g10 sp10 none V10)[0] = rPtr + 32#64 := by
    unfold b5_g_24; rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 23) sp10 g10 0 20 32 (by decide)]
    exact congrArg (· + 32#64) hg20
  have h24_19 : (b5_g_24 base g10 sp10 none V10)[19] = aPtr := by
    unfold b5_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h25_1 : (b5_g_25 base g10 sp10 none V10)[1] = aPtr + 32#64 := by
    unfold b5_g_25; generalize hg24 : b5_g_24 base g10 sp10 none V10 = g24; rw [hg24] at h24_19
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 24) sp10 g24 1 19 32 (by decide)]
    exact congrArg (· + 32#64) h24_19
  refine ⟨n5, s11, r5, hAt11, hSt11.1, hSt11.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt11 (by decide)]
    unfold b5_g_26; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_25; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h24_0]
  · rw [gprAt_of_atState hSt11 (by decide)]
    unfold b5_g_26; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h25_1]
  · rw [gprAt_of_atState hSt11 (by decide)]
    unfold b5_g_26; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 25) sp10 _ 2 0]
    dsimp only [sp10]; rw [hsp10]; bv_omega
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt11 hi, gprAt_eq_getElem hi]
    unfold b5_g_26; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_25; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_24; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt11 hu, el0ReadByte_of_atState hSt10 hu]

private theorem aff_b6_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr : BitVec 64} (hCode : CodeAt E base) (s₀ s12 : State)
    (hW12 : Walks (seeReset s₀) (seeReset s12)) (h20 : gprAt s12 20 = rPtr) :
    Contract E (pcAt base 27) (pcAt base 28) (fun s => s = s12)
      (fun s13 =>
        Walks (seeReset s₀) (seeReset s13) ∧ s13.regs.SP_EL0 = s12.regs.SP_EL0 ∧
        gprAt s13 0 = rPtr ∧ (∀ i, 19 ≤ i → i ≤ 29 → gprAt s13 i = gprAt s12 i) ∧
        MemAgreeOn (fun q => Untagged q) s12 s13) := by
  intro s hAt hsEq; subst s
  let g12 := s12.regs.gpr; let sp12 := s12.regs.SP_EL0; let V12 := el0ReadByte? (seeReset s12)
  have hSt12 : atState s₀ g12 sp12 none V12 s12 := atState_of_walk hW12
  have hg20 : g12[20] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  obtain ⟨n6, s13, r6, hAt13, hSt13⟩ := block6 E good det s₀ base g12 sp12 none V12 hCode ⟨trivial⟩ s12 hAt hSt12
  dsimp only [atSnap, block6_out] at hSt13
  refine ⟨n6, s13, r6, hAt13, hSt13.1, hSt13.2.2.1, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt13 (by decide)]; unfold b6_g_28
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g12 20 0 (by decide)]; exact hg20
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt13 hi, gprAt_eq_getElem hi]; unfold b6_g_28
    rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 20, 0, 31, 0⟩).Rd.toNat = 0 by decide]; omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt13 hu, el0ReadByte_of_atState hSt12 hu]

private theorem aff_b7_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr : BitVec 64} (hCode : CodeAt E base) (s₀ s14 : State)
    (hW14 : Walks (seeReset s₀) (seeReset s14)) (h20 : gprAt s14 20 = rPtr) :
    Contract E (pcAt base 29) (pcAt base 30) (fun s => s = s14)
      (fun s15 =>
        Walks (seeReset s₀) (seeReset s15) ∧ s15.regs.SP_EL0 = s14.regs.SP_EL0 ∧
        gprAt s15 0 = rPtr + 32#64 ∧ (∀ i, 19 ≤ i → i ≤ 29 → gprAt s15 i = gprAt s14 i) ∧
        MemAgreeOn (fun q => Untagged q) s14 s15) := by
  intro s hAt hsEq; subst s
  let g14 := s14.regs.gpr; let sp14 := s14.regs.SP_EL0; let V14 := el0ReadByte? (seeReset s14)
  have hSt14 : atState s₀ g14 sp14 none V14 s14 := atState_of_walk hW14
  have hg20 : g14[20] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  obtain ⟨n7, s15, r7, hAt15, hSt15⟩ := block7 E good det s₀ base g14 sp14 none V14 hCode ⟨trivial⟩ s14 hAt hSt14
  dsimp only [atSnap, block7_out] at hSt15
  refine ⟨n7, s15, r7, hAt15, hSt15.1, hSt15.2.2.1, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt15 (by decide)]; unfold b7_g_30
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 29) sp14 g14 0 20 32 (by decide)]
    exact congrArg (· + 32#64) hg20
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt15 hi, gprAt_eq_getElem hi]; unfold b7_g_30
    rw [getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt15 hu, el0ReadByte_of_atState hSt14 hu]

private theorem aff_b8_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr retPC : BitVec 64} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 34) 0xd65f03c0#32) (s₀ s16 : State)
    (hPre : GejToAffinePre E stacks pres rPtr aPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hW16 : Walks (seeReset s₀) (seeReset s16))
    (hsp16 : s16.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (hFrame : AffFrame128Saved s16 s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 20) (gprAt s₀ 19)) :
    Contract E (pcAt base 31) retPC (fun s => s = s16)
      (fun t =>
        t.regs.SP_EL0 = s₀.regs.SP_EL0 ∧
        gprAt t 19 = gprAt s₀ 19 ∧ gprAt t 20 = gprAt s₀ 20 ∧
        gprAt t 29 = gprAt s₀ 29 ∧ gprAt t 30 = gprAt s₀ 30 ∧
        (∀ i, 21 ≤ i → i ≤ 28 → gprAt t i = gprAt s16 i) ∧
        MemAgreeOn (fun q => Untagged q) s16 t) := by
  intro s hAt hsEq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g16 := s16.regs.gpr; let V16 := el0ReadByte? (seeReset s16)
  have hSt16 : atState s₀ g16 (sp0 - 128#64) none V16 s16 := by rw [← hsp16]; exact atState_of_walk hW16
  have hspGe : 128 ≤ sp0.toNat := hPre.spGe128
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub32 : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hsub16 : (sp0 - 16#64).toNat = sp0.toNat - 16 := sp_sub_toNat (by omega)
  have hOk8 : Block8Ok E s₀ base g16 (sp0 - 128#64) none V16 g0[20] g0[19] g0[29] g0[30] := by
    have hsp_al : ((sp0 - 128#64) != ArmFull.Functions.Align_bits (sp0 - 128#64) 16) = false := hPre.sp128Align
    have hFr1' : ∀ j < 16, el0ReadByte? s16 (sp0 - 32#64 + BitVec.ofNat 64 j) =
        some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8) := by
      intro j hj; have h := hFrame.1 j hj
      rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    have hFr2' : ∀ j < 16, el0ReadByte? s16 (sp0 - 16#64 + BitVec.ofNat 64 j) =
        some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8) := by
      intro j hj; have h := hFrame.2 j hj
      rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    refine ⟨?_, fun _ => hsp_al, ?_, fun _ => hsp_al⟩
    · rw [baseOf_sp, aff_ldpOff_112, show sp0 - 128#64 + 112#64 = sp0 - 16#64 by bv_omega]
      refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hsub16]; omega⟩
      · dsimp only [V16]; rw [el0ReadByte_seeReset]; exact hFr2' j hj
      · have heq := bv_sub_add sp0 (frame := 32) (show sp0 - 32#64 + 16#64 = sp0 - 16#64 by bv_omega) j
        rw [heq]; exact hPre.frameNormal (16 + j) (by omega)
    · rw [baseOf_sp, aff_ldpOff_96, show sp0 - 128#64 + 96#64 = sp0 - 32#64 by bv_omega]
      refine ⟨fun j hj => ?_, fun j hj => hPre.frameNormal j (by omega), by rw [hsub32]; omega⟩
      dsimp only [V16]; rw [el0ReadByte_seeReset]; exact hFr1' j hj
  obtain ⟨n8, s17, r8, hAt17, hSt17⟩ :=
    block8 E good det s₀ base g16 (sp0 - 128#64) none V16 g0[20] g0[19] g0[29] g0[30] hCode hOk8 s16 hAt hSt16
  dsimp only [atSnap, block8_out] at hSt17
  obtain ⟨retW, hRetMem⟩ := hPre.retMapped
  rw [hg30] at hRetMem
  have hlr17 : (b8_g_33 base g16 (sp0 - 128#64) none V16 g0[20] g0[19] g0[29] g0[30])[30] = retPC := by
    unfold b8_g_33; rw [getElem_setIfInBounds_eq _ (by decide), ← gprAt_eq_getElem (by decide)]; exact hg30
  have cRet := stepRetSnap good det hRetCode hRetMem hlr17
    (s₀ := s₀) (g := b8_g_33 base g16 (sp0 - 128#64) none V16 g0[20] g0[19] g0[29] g0[30])
    (sp := b8_sp_34 base g16 (sp0 - 128#64) none V16 g0[20] g0[19] g0[29] g0[30])
    (fl := none) (V := V16)
  obtain ⟨nret, t, rret, hAtRet, hStRet⟩ := cRet s17 hAt17 hSt17
  refine ⟨n8 + nret, t, r8.append rret, hAtRet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStRet.2.2.1]; unfold b8_sp_34
    rw [addImm_sp_val (pcAt base 33) (sp0 - 128#64) _ 31 128]; dsimp only [sp0]; bv_omega
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b8_g_33 b8_g_32
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b8_g_33 b8_g_32
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b8_g_33; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b8_g_33; rw [getElem_setIfInBounds_eq _ (by decide)]
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    unfold b8_g_33 b8_g_32
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hStRet hu, el0ReadByte_of_atState hSt16 hu]

/-! ## Main Theorem: `ct_gej_to_affine` Binary→Math Soundness -/

/-- End-to-end binary→math soundness of `ct_gej_to_affine` (35 words, `entry -> retPC`):
produces canonical `r : GeVal` at `rPtr` with `r.toAffPt = a.toJacPt.toAff`,
preserving all callee-saved registers and all untagged memory outside `rPtr` (72B) and
the `128 + gejToAffineFeStack` stack scratch region. -/
theorem ct_gej_to_affine_contract
    [FL : FieldLaw Fp] (hc : FpCompat FL)
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 34) 0xd65f03c0#32)
    (sites : GejToAffineSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) :
    ∀ (s₀ : State) (retPC rPtr aPtr : BitVec 64) (a : GejVal) (P : BitVec 64 → Prop),
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 72 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (128 + gejToAffineFeStack stacks) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          GejToAffinePre E stacks pres rPtr aPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 30 = retPC ∧
          GejMemAt s aPtr a)
        (fun t =>
          (∃ r : GeVal,
            GeMemAt t rPtr r ∧
            GeCanonical r ∧
            r.toAffPt = a.toJacPt.toAff) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC rPtr aPtr a P hP_unt hP_r hP_stk
  intro s hAt ⟨hsEq, hPre, hg0, hg1, hg30, hGejA⟩
  subst s
  let sp0 := s₀.regs.SP_EL0
  let maxD := gejToAffineFeStack stacks
  have hspGe : 128 ≤ sp0.toNat := hPre.spGe128
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub128 : (sp0 - 128#64).toNat = sp0.toNat - 128 := sp_sub_toNat hspGe
  have hsub96  : (sp0 - 96#64).toNat = sp0.toNat - 96 := sp_sub_toNat (by omega)
  have hsub64  : (sp0 - 64#64).toNat = sp0.toNat - 64 := sp_sub_toNat (by omega)
  have hsub32  : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hUnt_r : ∀ va, InRange rPtr 72 va → Untagged va := fun _ h => untagged_of_inRange hPre.rLow h
  have hUnt_a : ∀ va, InRange aPtr 96 va → Untagged va := fun _ h => untagged_of_inRange hPre.aLow h
  have hUnt_fr : ∀ va, InRange (sp0 - 128#64) 128 va → Untagged va := fun _ h =>
    untagged_of_inRange (base := sp0 - 128#64) (n := 128) (by rw [hsub128]; omega) h
  -- Subrange helpers for rPtr (72B), aPtr (96B), and frame (128B)
  have hr0  : ∀ {q}, InRange rPtr 32 q → InRange rPtr 72 q := fun h => inRange_sub (off := 0) (len := 32) (total := 72) (by omega) (by simpa using h)
  have hr32 : ∀ {q}, InRange (rPtr + 32#64) 32 q → InRange rPtr 72 q := fun h => inRange_sub (off := 32) (len := 32) (total := 72) (by omega) h
  have hr64 : ∀ {q}, InRange (rPtr + 64#64) 8 q → InRange rPtr 72 q := fun h => inRange_sub (off := 64) (len := 8) (total := 72) (by omega) h
  have ha0  : ∀ {q}, InRange aPtr 32 q → InRange aPtr 96 q := fun h => inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h)
  have ha32 : ∀ {q}, InRange (aPtr + 32#64) 32 q → InRange aPtr 96 q := fun h => inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h
  have ha64 : ∀ {q}, InRange (aPtr + 64#64) 32 q → InRange aPtr 96 q := fun h => inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h
  have hf_z3   : ∀ {q}, InRange (sp0 - 128#64) 32 q → InRange (sp0 - 128#64) 128 q := fun h => inRange_sub (off := 0) (len := 32) (total := 128) (by omega) (by simpa using h)
  have hf_z2   : ∀ {q}, InRange (sp0 - 96#64) 32 q → InRange (sp0 - 128#64) 128 q := fun h =>
    inRange_sub (off := 32) (len := 32) (total := 128) (by omega) (by rwa [bv_sub128_add32])
  have hf_zinv : ∀ {q}, InRange (sp0 - 64#64) 32 q → InRange (sp0 - 128#64) 128 q := fun h =>
    inRange_sub (off := 64) (len := 32) (total := 128) (by omega) (by rwa [bv_sub128_add64])
  have hf_save : ∀ {q}, InRange (sp0 - 32#64) 32 q → InRange (sp0 - 128#64) 128 q := fun h =>
    inRange_sub (off := 96) (len := 32) (total := 128) (by omega) (by rwa [bv_sub128_add96])
  -- Disjointness between the 4 32-byte frame slots [z3, z2, zinv, save]
  have hFrLow : (sp0 - 128#64).toNat + 128 ≤ 2 ^ 55 := by rw [hsub128]; omega
  have hdisj_fr : ∀ {o1 o2 : Nat}, o1 + 32 ≤ 128 → o2 + 32 ≤ 128 → (o1 + 32 ≤ o2 ∨ o2 + 32 ≤ o1) →
      DisjointRange (sp0 - 128#64 + BitVec.ofNat 64 o1) 32 (sp0 - 128#64 + BitVec.ofNat 64 o2) 32 :=
    fun h1 h2 hs => range_sub_disj hFrLow h1 h2 hs
  -- Low bounds for all FE pointers
  have hLowR0  : rPtr.toNat + 32 ≤ 2 ^ 55 := by have := hPre.rLow; omega
  have hLowR32 : (rPtr + 32#64).toNat + 32 ≤ 2 ^ 55 := by have := hPre.rLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowA0  : aPtr.toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; omega
  have hLowA32 : (aPtr + 32#64).toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowA64 : (aPtr + 64#64).toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowZ3   : (sp0 - 128#64).toNat + 32 ≤ 2 ^ 55 := by rw [hsub128]; omega
  have hLowZ2   : (sp0 - 96#64).toNat + 32 ≤ 2 ^ 55 := by rw [hsub96]; omega
  have hLowZinv : (sp0 - 64#64).toNat + 32 ≤ 2 ^ 55 := by rw [hsub64]; omega
  -- Max stack depth inequalities
  have hd_iz   : stacks.isZero ≤ maxD := by dsimp only [maxD, gejToAffineFeStack]; omega
  have hd_inv  : stacks.inv    ≤ maxD := by dsimp only [maxD, gejToAffineFeStack]; omega
  have hd_sqr  : stacks.sqr    ≤ maxD := by dsimp only [maxD, gejToAffineFeStack]; omega
  have hd_mul  : stacks.mul    ≤ maxD := by dsimp only [maxD, gejToAffineFeStack]; omega
  have hd_norm : stacks.norm   ≤ maxD := by dsimp only [maxD, gejToAffineFeStack]; omega
  -- Block 0: PC 0 -> 7
  obtain ⟨n0, s1, r0, hAt1, hW1, hsp1, hs1_0, hs1_19, hs1_20, hs1_29, hs1_21, hAg01, hFr1⟩ :=
    aff_b0_summary good det hCode s₀ hPre hg0 hg1 s₀ hAt rfl
  have hAx_1 := feMemAt_of_memAgree_all hGejA.1 hAg01 (fun va h => ⟨hUnt_a va (ha0 h), fun hs => hPre.aDisjFrame va (ha0 h) (hf_save hs)⟩)
  have hAy_1 := feMemAt_of_memAgree_all hGejA.2.1 hAg01 (fun va h => ⟨hUnt_a va (ha32 h), fun hs => hPre.aDisjFrame va (ha32 h) (hf_save hs)⟩)
  have hAz_1 := feMemAt_of_memAgree_all hGejA.2.2 hAg01 (fun va h => ⟨hUnt_a va (ha64 h), fun hs => hPre.aDisjFrame va (ha64 h) (hf_save hs)⟩)
  -- Call 1 (BL 7): ct_fe_is_zero(aPtr + 64) -> PC 8
  let P1 : BitVec 64 → Prop := fun va => ¬ InStackScratch (sp0 - 128#64) stacks.isZero va
  have hpc8 : pcAt base 7 + 4#64 = pcAt base 8 := aff_pcAt_step base 7
  have cC1 := call_fe_isZero good det sites.bl7 hFe.isZero s₀ s1 (aPtr + 64#64) a.z P1 hW1 hLowA64
    (fun va h => by rw [hsp1]; exact h) (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp1)).1) hs1_0 hAz_1
  rw [hpc8] at cC1
  obtain ⟨nc1, s2, rc1, hAt2, hW2, hInf0, hsp2, hs2_cs, hAg12⟩ := cC1 s1 hAt1 rfl
  have hsp2' : s2.regs.SP_EL0 = sp0 - 128#64 := hsp2.trans hsp1
  have hAx_2 := feMemAt_of_memAgree_all hAx_1 hAg12 (fun va h => ⟨hUnt_a va (ha0 h), hPre.aDisjScratch stacks.isZero hd_iz va (ha0 h)⟩)
  have hAy_2 := feMemAt_of_memAgree_all hAy_1 hAg12 (fun va h => ⟨hUnt_a va (ha32 h), hPre.aDisjScratch stacks.isZero hd_iz va (ha32 h)⟩)
  have hAz_2 := feMemAt_of_memAgree_all hAz_1 hAg12 (fun va h => ⟨hUnt_a va (ha64 h), hPre.aDisjScratch stacks.isZero hd_iz va (ha64 h)⟩)
  -- Block 1: PC 8 -> 11 (stores r->inf = hInf0, sets x0 = zinv, x1 = a->z)
  let infVal : BitVec 64 := if a.z.val % secpP == 0 then 1#64 else 0#64
  obtain ⟨n1, s3, r1, hAt3, hW3, hsp3, hRInf_3, hs3_0, hs3_1, hs3_cs, hAg23⟩ :=
    aff_b1_summary good det hCode s₀ s2 hPre hW2 hInf0
      ((hs2_cs 19 (by omega) (by omega)).trans hs1_19)
      ((hs2_cs 20 (by omega) (by omega)).trans hs1_20)
      ((hs2_cs 29 (by omega) (by omega)).trans hs1_29) s2 hAt2 rfl
  have hsp3' : s3.regs.SP_EL0 = sp0 - 128#64 := hsp3.trans hsp2'
  have hAx_3 := feMemAt_of_memAgree_all hAx_2 hAg23 (fun va h => ⟨hUnt_a va (ha0 h), fun hr => hPre.rDisjA va (hr64 hr) (ha0 h)⟩)
  have hAy_3 := feMemAt_of_memAgree_all hAy_2 hAg23 (fun va h => ⟨hUnt_a va (ha32 h), fun hr => hPre.rDisjA va (hr64 hr) (ha32 h)⟩)
  have hAz_3 := feMemAt_of_memAgree_all hAz_2 hAg23 (fun va h => ⟨hUnt_a va (ha64 h), fun hr => hPre.rDisjA va (hr64 hr) (ha64 h)⟩)
  -- Call 2 (BL 11): ct_fe_inv(&zinv, &a->z) -> PC 12
  let P2 : BitVec 64 → Prop := fun va => ¬ InRange (sp0 - 64#64) 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.inv va
  have hpc12 : pcAt base 11 + 4#64 = pcAt base 12 := aff_pcAt_step base 11
  have cC2 := call_fe_inv good det sites.bl11 hFe.inv s₀ s3 (sp0 - 64#64) (aPtr + 64#64) a.z P2 hW3 hLowA64
    (fun _ h => h.1) (fun va h => by rw [hsp3']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp3')).2.1) hs3_0 hs3_1 hAz_3
  rw [hpc12] at cC2
  obtain ⟨nc2, s4, rc2, hAt4, hW4, ⟨zinv, hZinv_4, _, hzinv0, hzinv1⟩, hsp4, hs4_cs, hAg34⟩ := cC2 s3 hAt3 rfl
  have hsp4' : s4.regs.SP_EL0 = sp0 - 128#64 := hsp4.trans hsp3'
  have hAx_4 := feMemAt_of_memAgree_all hAx_3 hAg34 (fun va h => ⟨hUnt_a va (ha0 h), fun hz => hPre.aDisjFrame va (ha0 h) (hf_zinv hz), hPre.aDisjScratch stacks.inv hd_inv va (ha0 h)⟩)
  have hAy_4 := feMemAt_of_memAgree_all hAy_3 hAg34 (fun va h => ⟨hUnt_a va (ha32 h), fun hz => hPre.aDisjFrame va (ha32 h) (hf_zinv hz), hPre.aDisjScratch stacks.inv hd_inv va (ha32 h)⟩)
  have hRInf_4 := word64At_of_memAgree_all hRInf_3 hAg34 (fun va h => ⟨hUnt_r va (hr64 h), fun hz => hPre.rDisjFrame va (hr64 h) (hf_zinv hz), hPre.rDisjScratch stacks.inv hd_inv va (hr64 h)⟩)
  -- Block 2: PC 12 -> 14
  have hs4_29 : gprAt s4 29 = sp0 - 32#64 := (hs4_cs 29 (by omega) (by omega)).trans ((hs3_cs 29 (by omega) (by omega)).trans ((hs2_cs 29 (by omega) (by omega)).trans hs1_29))
  obtain ⟨n2, s5, r2, hAt5, hW5, hsp5, hs5_0, hs5_1, hs5_cs, hAg45⟩ :=
    aff_b2_summary good det hCode s₀ s4 hW4 hsp4' hs4_29 s4 hAt4 rfl
  have hsp5' : s5.regs.SP_EL0 = sp0 - 128#64 := hsp5.trans hsp4'
  have hZinv_5 := feMemAt_of_memAgree_all hZinv_4 hAg45 (fun va h => hUnt_fr va (hf_zinv h))
  -- Call 3 (BL 14): ct_fe_sqr(&z2, &zinv) -> PC 15
  let P3 : BitVec 64 → Prop := fun va => ¬ InRange (sp0 - 96#64) 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.sqr va
  have hpc15 : pcAt base 14 + 4#64 = pcAt base 15 := aff_pcAt_step base 14
  have cC3 := call_fe_sqr good det sites.bl14 hFe.sqr s₀ s5 (sp0 - 96#64) (sp0 - 64#64) zinv P3 hW5 hLowZinv
    (fun _ h => h.1) (fun va h => by rw [hsp5']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp5')).2.2.1) hs5_0 hs5_1 hZinv_5
  rw [hpc15] at cC3
  obtain ⟨nc3, s6, rc3, hAt6, hW6, ⟨z2, hZ2_6, _, hz2⟩, hsp6, hs6_cs, hAg56⟩ := cC3 s5 hAt5 rfl
  have hsp6' : s6.regs.SP_EL0 = sp0 - 128#64 := hsp6.trans hsp5'
  have hAg46 : MemAgreeOn (fun q => Untagged q ∧ P3 q) s4 s6 := fun q ⟨hu, hq⟩ => (hAg56 q ⟨hu, hq⟩).trans (hAg45 q hu)
  have hZinv_6 := feMemAt_of_memAgree_all hZinv_4 hAg46 (fun va h =>
    ⟨hUnt_fr va (hf_zinv h),
     fun hz2' => hdisj_fr (o1 := 32) (o2 := 64) (by omega) (by omega) (Or.inl (by omega)) va
       (by rwa [bv_sub128_add32])
       (by rwa [bv_sub128_add64]),
     hPre.frameDisjScratch stacks.sqr hd_sqr va (hf_zinv h)⟩)
  have hAx_6 := feMemAt_of_memAgree_all hAx_4 hAg46 (fun va h => ⟨hUnt_a va (ha0 h), fun hz => hPre.aDisjFrame va (ha0 h) (hf_z2 hz), hPre.aDisjScratch stacks.sqr hd_sqr va (ha0 h)⟩)
  have hAy_6 := feMemAt_of_memAgree_all hAy_4 hAg46 (fun va h => ⟨hUnt_a va (ha32 h), fun hz => hPre.aDisjFrame va (ha32 h) (hf_z2 hz), hPre.aDisjScratch stacks.sqr hd_sqr va (ha32 h)⟩)
  have hRInf_6 := word64At_of_memAgree_all hRInf_4 hAg46 (fun va h => ⟨hUnt_r va (hr64 h), fun hz => hPre.rDisjFrame va (hr64 h) (hf_z2 hz), hPre.rDisjScratch stacks.sqr hd_sqr va (hr64 h)⟩)
  -- Block 3: PC 15 -> 18
  have hs6_29 : gprAt s6 29 = sp0 - 32#64 := (hs6_cs 29 (by omega) (by omega)).trans ((hs5_cs 29 (by omega) (by omega)).trans hs4_29)
  obtain ⟨n3, s7, r3, hAt7, hW7, hsp7, hs7_0, hs7_1, hs7_2, hs7_cs, hAg67⟩ :=
    aff_b3_summary good det hCode s₀ s6 hW6 hsp6' hs6_29 s6 hAt6 rfl
  have hsp7' : s7.regs.SP_EL0 = sp0 - 128#64 := hsp7.trans hsp6'
  have hZ2_7   := feMemAt_of_memAgree_all hZ2_6 hAg67 (fun va h => hUnt_fr va (hf_z2 h))
  have hZinv_7 := feMemAt_of_memAgree_all hZinv_6 hAg67 (fun va h => hUnt_fr va (hf_zinv h))
  -- Call 4 (BL 18): ct_fe_mul(&z3, &z2, &zinv) -> PC 19
  let P4 : BitVec 64 → Prop := fun va => ¬ InRange (sp0 - 128#64) 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.mul va
  have hpc19 : pcAt base 18 + 4#64 = pcAt base 19 := aff_pcAt_step base 18
  have cC4 := call_fe_mul good det sites.bl18 hFe.mul s₀ s7 (sp0 - 128#64) (sp0 - 96#64) (sp0 - 64#64) z2 zinv P4 hW7 hLowZ2 hLowZinv
    (fun _ h => h.1) (fun va h => by rw [hsp7']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp7')).2.2.2.1) hs7_0 hs7_1 hs7_2 hZ2_7 hZinv_7
  rw [hpc19] at cC4
  obtain ⟨nc4, s8, rc4, hAt8, hW8, ⟨z3, hZ3_8, _, hz3⟩, hsp8, hs8_cs, hAg78⟩ := cC4 s7 hAt7 rfl
  have hsp8' : s8.regs.SP_EL0 = sp0 - 128#64 := hsp8.trans hsp7'
  have hAg68 : MemAgreeOn (fun q => Untagged q ∧ P4 q) s6 s8 := fun q ⟨hu, hq⟩ => (hAg78 q ⟨hu, hq⟩).trans (hAg67 q hu)
  have hZ2_8 := feMemAt_of_memAgree_all hZ2_6 hAg68 (fun va h =>
    ⟨hUnt_fr va (hf_z2 h),
     fun hz3' => hdisj_fr (o1 := 0) (o2 := 32) (by omega) (by omega) (Or.inl (by omega)) va
       (by simpa using hz3') (by rwa [bv_sub128_add32]),
     hPre.frameDisjScratch stacks.mul hd_mul va (hf_z2 h)⟩)
  have hAx_8 := feMemAt_of_memAgree_all hAx_6 hAg68 (fun va h => ⟨hUnt_a va (ha0 h), fun hz => hPre.aDisjFrame va (ha0 h) (hf_z3 hz), hPre.aDisjScratch stacks.mul hd_mul va (ha0 h)⟩)
  have hAy_8 := feMemAt_of_memAgree_all hAy_6 hAg68 (fun va h => ⟨hUnt_a va (ha32 h), fun hz => hPre.aDisjFrame va (ha32 h) (hf_z3 hz), hPre.aDisjScratch stacks.mul hd_mul va (ha32 h)⟩)
  have hRInf_8 := word64At_of_memAgree_all hRInf_6 hAg68 (fun va h => ⟨hUnt_r va (hr64 h), fun hz => hPre.rDisjFrame va (hr64 h) (hf_z3 hz), hPre.rDisjScratch stacks.mul hd_mul va (hr64 h)⟩)
  -- Block 4: PC 19 -> 22
  have hs8_19 : gprAt s8 19 = aPtr := (hs8_cs 19 (by omega) (by omega)).trans ((hs7_cs 19 (by omega) (by omega)).trans
    ((hs6_cs 19 (by omega) (by omega)).trans ((hs5_cs 19 (by omega) (by omega)).trans
    ((hs4_cs 19 (by omega) (by omega)).trans ((hs3_cs 19 (by omega) (by omega)).trans
    ((hs2_cs 19 (by omega) (by omega)).trans hs1_19))))))
  have hs8_20 : gprAt s8 20 = rPtr := (hs8_cs 20 (by omega) (by omega)).trans ((hs7_cs 20 (by omega) (by omega)).trans
    ((hs6_cs 20 (by omega) (by omega)).trans ((hs5_cs 20 (by omega) (by omega)).trans
    ((hs4_cs 20 (by omega) (by omega)).trans ((hs3_cs 20 (by omega) (by omega)).trans
    ((hs2_cs 20 (by omega) (by omega)).trans hs1_20))))))
  obtain ⟨n4, s9, r4, hAt9, hW9, hsp9, hs9_0, hs9_1, hs9_2, hs9_cs, hAg89⟩ :=
    aff_b4_summary good det hCode s₀ s8 hW8 hsp8' hs8_19 hs8_20 s8 hAt8 rfl
  have hsp9' : s9.regs.SP_EL0 = sp0 - 128#64 := hsp9.trans hsp8'
  have hAx_9 := feMemAt_of_memAgree_all hAx_8 hAg89 (fun va h => hUnt_a va (ha0 h))
  have hZ2_9 := feMemAt_of_memAgree_all hZ2_8 hAg89 (fun va h => hUnt_fr va (hf_z2 h))
  -- Call 5 (BL 22): ct_fe_mul(&r->x, &a->x, &z2) -> PC 23
  let P5 : BitVec 64 → Prop := fun va => ¬ InRange rPtr 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.mul va
  have hpc23 : pcAt base 22 + 4#64 = pcAt base 23 := aff_pcAt_step base 22
  have cC5 := call_fe_mul good det sites.bl22 hFe.mul s₀ s9 rPtr aPtr (sp0 - 96#64) a.x z2 P5 hW9 hLowA0 hLowZ2
    (fun _ h => h.1) (fun va h => by rw [hsp9']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp9')).2.2.2.2.1) hs9_0 hs9_1 hs9_2 hAx_9 hZ2_9
  rw [hpc23] at cC5
  obtain ⟨nc5, s10, rc5, hAt10, hW10, ⟨rx0, hRx0_10, _, hrx0⟩, hsp10, hs10_cs, hAg910⟩ := cC5 s9 hAt9 rfl
  have hsp10' : s10.regs.SP_EL0 = sp0 - 128#64 := hsp10.trans hsp9'
  have hAg810 : MemAgreeOn (fun q => Untagged q ∧ P5 q) s8 s10 := fun q ⟨hu, hq⟩ => (hAg910 q ⟨hu, hq⟩).trans (hAg89 q hu)
  have hAy_10 := feMemAt_of_memAgree_all hAy_8 hAg810 (fun va h => ⟨hUnt_a va (ha32 h), fun hr => hPre.rDisjA va (hr0 hr) (ha32 h), hPre.aDisjScratch stacks.mul hd_mul va (ha32 h)⟩)
  have hZ3_10 := feMemAt_of_memAgree_all hZ3_8 hAg810 (fun va h => ⟨hUnt_fr va (hf_z3 h), fun hr => hPre.rDisjFrame va (hr0 hr) (hf_z3 h), hPre.frameDisjScratch stacks.mul hd_mul va (hf_z3 h)⟩)
  have hRInf_10 := word64At_of_memAgree_all hRInf_8 hAg810 (fun va h =>
    ⟨hUnt_r va (hr64 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 64) (len2 := 8) (by omega) (by omega) (Or.inl (by omega)) va (by simpa using hr) h,
     hPre.rDisjScratch stacks.mul hd_mul va (hr64 h)⟩)
  -- Block 5: PC 23 -> 26
  have hs10_19 : gprAt s10 19 = aPtr := (hs10_cs 19 (by omega) (by omega)).trans ((hs9_cs 19 (by omega) (by omega)).trans hs8_19)
  have hs10_20 : gprAt s10 20 = rPtr := (hs10_cs 20 (by omega) (by omega)).trans ((hs9_cs 20 (by omega) (by omega)).trans hs8_20)
  obtain ⟨n5, s11, r5, hAt11, hW11, hsp11, hs11_0, hs11_1, hs11_2, hs11_cs, hAg1011⟩ :=
    aff_b5_summary good det hCode s₀ s10 hW10 hsp10' hs10_19 hs10_20 s10 hAt10 rfl
  have hsp11' : s11.regs.SP_EL0 = sp0 - 128#64 := hsp11.trans hsp10'
  have hAy_11 := feMemAt_of_memAgree_all hAy_10 hAg1011 (fun va h => hUnt_a va (ha32 h))
  have hZ3_11 := feMemAt_of_memAgree_all hZ3_10 hAg1011 (fun va h => hUnt_fr va (hf_z3 h))
  -- Call 6 (BL 26): ct_fe_mul(&r->y, &a->y, &z3) -> PC 27
  let P6 : BitVec 64 → Prop := fun va => ¬ InRange (rPtr + 32#64) 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.mul va
  have hpc27 : pcAt base 26 + 4#64 = pcAt base 27 := aff_pcAt_step base 26
  have cC6 := call_fe_mul good det sites.bl26 hFe.mul s₀ s11 (rPtr + 32#64) (aPtr + 32#64) (sp0 - 128#64) a.y z3 P6 hW11 hLowA32 hLowZ3
    (fun _ h => h.1) (fun va h => by rw [hsp11']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp11')).2.2.2.2.2.1) hs11_0 hs11_1 hs11_2 hAy_11 hZ3_11
  rw [hpc27] at cC6
  obtain ⟨nc6, s12, rc6, hAt12, hW12, ⟨ry0, hRy0_12, _, hry0⟩, hsp12, hs12_cs, hAg1112⟩ := cC6 s11 hAt11 rfl
  have hsp12' : s12.regs.SP_EL0 = sp0 - 128#64 := hsp12.trans hsp11'
  have hAg1012 : MemAgreeOn (fun q => Untagged q ∧ P6 q) s10 s12 := fun q ⟨hu, hq⟩ => (hAg1112 q ⟨hu, hq⟩).trans (hAg1011 q hu)
  have hRx0_12 := feMemAt_of_memAgree_all hRx0_10 hAg1012 (fun va h =>
    ⟨hUnt_r va (hr0 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32) (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h) hr,
     hPre.rDisjScratch stacks.mul hd_mul va (hr0 h)⟩)
  have hRInf_12 := word64At_of_memAgree_all hRInf_10 hAg1012 (fun va h =>
    ⟨hUnt_r va (hr64 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 32) (len1 := 32) (off2 := 64) (len2 := 8) (by omega) (by omega) (Or.inl (by omega)) va hr h,
     hPre.rDisjScratch stacks.mul hd_mul va (hr64 h)⟩)
  -- Block 6: PC 27 -> 28
  have hs12_20 : gprAt s12 20 = rPtr := (hs12_cs 20 (by omega) (by omega)).trans ((hs11_cs 20 (by omega) (by omega)).trans hs10_20)
  obtain ⟨n6, s13, r6, hAt13, hW13, hsp13, hs13_0, hs13_cs, hAg1213⟩ :=
    aff_b6_summary good det hCode s₀ s12 hW12 hs12_20 s12 hAt12 rfl
  have hsp13' : s13.regs.SP_EL0 = sp0 - 128#64 := hsp13.trans hsp12'
  have hRx0_13 := feMemAt_of_memAgree_all hRx0_12 hAg1213 (fun va h => hUnt_r va (hr0 h))
  -- Call 7 (BL 28): ct_fe_norm(&r->x) -> PC 29
  let P7 : BitVec 64 → Prop := fun va => ¬ InRange rPtr 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.norm va
  have hpc29 : pcAt base 28 + 4#64 = pcAt base 29 := aff_pcAt_step base 28
  have cC7 := call_fe_norm good det sites.bl28 hFe.norm s₀ s13 rPtr rx0 P7 hW13 hLowR0
    (fun _ h => h.1) (fun va h => by rw [hsp13']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp13')).2.2.2.2.2.2.1) hs13_0 hRx0_13
  rw [hpc29] at cC7
  obtain ⟨nc7, s14, rc7, hAt14, hW14, ⟨rx, hRx_14, hrx_c, hrx_m⟩, hsp14, hs14_cs, hAg1314⟩ := cC7 s13 hAt13 rfl
  have hsp14' : s14.regs.SP_EL0 = sp0 - 128#64 := hsp14.trans hsp13'
  have hAg1214 : MemAgreeOn (fun q => Untagged q ∧ P7 q) s12 s14 := fun q ⟨hu, hq⟩ => (hAg1314 q ⟨hu, hq⟩).trans (hAg1213 q hu)
  have hRy0_14 := feMemAt_of_memAgree_all hRy0_12 hAg1214 (fun va h =>
    ⟨hUnt_r va (hr32 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32) (by omega) (by omega) (Or.inl (by omega)) va (by simpa using hr) h,
     hPre.rDisjScratch stacks.norm hd_norm va (hr32 h)⟩)
  have hRInf_14 := word64At_of_memAgree_all hRInf_12 hAg1214 (fun va h =>
    ⟨hUnt_r va (hr64 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 64) (len2 := 8) (by omega) (by omega) (Or.inl (by omega)) va (by simpa using hr) h,
     hPre.rDisjScratch stacks.norm hd_norm va (hr64 h)⟩)
  -- Block 7: PC 29 -> 30
  have hs14_20 : gprAt s14 20 = rPtr := (hs14_cs 20 (by omega) (by omega)).trans ((hs13_cs 20 (by omega) (by omega)).trans hs12_20)
  obtain ⟨n7, s15, r7, hAt15, hW15, hsp15, hs15_0, hs15_cs, hAg1415⟩ :=
    aff_b7_summary good det hCode s₀ s14 hW14 hs14_20 s14 hAt14 rfl
  have hsp15' : s15.regs.SP_EL0 = sp0 - 128#64 := hsp15.trans hsp14'
  have hRy0_15 := feMemAt_of_memAgree_all hRy0_14 hAg1415 (fun va h => hUnt_r va (hr32 h))
  -- Call 8 (BL 30): ct_fe_norm(&r->y) -> PC 31
  let P8 : BitVec 64 → Prop := fun va => ¬ InRange (rPtr + 32#64) 32 va ∧ ¬ InStackScratch (sp0 - 128#64) stacks.norm va
  have hpc31 : pcAt base 30 + 4#64 = pcAt base 31 := aff_pcAt_step base 30
  have cC8 := call_fe_norm good det sites.bl30 hFe.norm s₀ s15 (rPtr + 32#64) ry0 P8 hW15 hLowR32
    (fun _ h => h.1) (fun va h => by rw [hsp15']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp15')).2.2.2.2.2.2.2) hs15_0 hRy0_15
  rw [hpc31] at cC8
  obtain ⟨nc8, s16, rc8, hAt16, hW16, ⟨ry, hRy_16, hry_c, hry_m⟩, hsp16, hs16_cs, hAg1516⟩ := cC8 s15 hAt15 rfl
  have hsp16' : s16.regs.SP_EL0 = sp0 - 128#64 := hsp16.trans hsp15'
  have hAg1416 : MemAgreeOn (fun q => Untagged q ∧ P8 q) s14 s16 := fun q ⟨hu, hq⟩ => (hAg1516 q ⟨hu, hq⟩).trans (hAg1415 q hu)
  have hRx_16 := feMemAt_of_memAgree_all hRx_14 hAg1416 (fun va h =>
    ⟨hUnt_r va (hr0 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32) (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h) hr,
     hPre.rDisjScratch stacks.norm hd_norm va (hr0 h)⟩)
  have hRInf_16 := word64At_of_memAgree_all hRInf_14 hAg1416 (fun va h =>
    ⟨hUnt_r va (hr64 h),
     fun hr => range_sub_disj hPre.rLow (off1 := 32) (len1 := 32) (off2 := 64) (len2 := 8) (by omega) (by omega) (Or.inl (by omega)) va hr h,
     hPre.rDisjScratch stacks.norm hd_norm va (hr64 h)⟩)
  -- Saved frame [sp0 - 32, sp0) preserved from s1 to s16
  have hFr16 : AffFrame128Saved s16 sp0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 20) (gprAt s₀ 19) := by
    have hAg1_16 : ∀ va, InRange (sp0 - 32#64) 32 va → el0ReadByte? s16 va = el0ReadByte? s1 va := fun va hva => by
      have hu := hUnt_fr va (hf_save hva)
      have h12 : P1 va := hPre.frameDisjScratch stacks.isZero hd_iz va (hf_save hva)
      have h23 : ¬ InRange (rPtr + 64#64) 8 va := fun hr => hPre.rDisjFrame va (hr64 hr) (hf_save hva)
      have h34 : P2 va := ⟨fun hz => hdisj_fr (o1 := 64) (o2 := 96) (by omega) (by omega) (Or.inl (by omega)) va
          (by rwa [bv_sub128_add64]) (by rwa [bv_sub128_add96]),
        hPre.frameDisjScratch stacks.inv hd_inv va (hf_save hva)⟩
      have h46 : P3 va := ⟨fun hz => hdisj_fr (o1 := 32) (o2 := 96) (by omega) (by omega) (Or.inl (by omega)) va
          (by rwa [bv_sub128_add32]) (by rwa [bv_sub128_add96]),
        hPre.frameDisjScratch stacks.sqr hd_sqr va (hf_save hva)⟩
      have h68 : P4 va := ⟨fun hz => hdisj_fr (o1 := 0) (o2 := 96) (by omega) (by omega) (Or.inl (by omega)) va
          (by simpa using hz) (by rwa [bv_sub128_add96]),
        hPre.frameDisjScratch stacks.mul hd_mul va (hf_save hva)⟩
      have h810 : P5 va := ⟨fun hr => hPre.rDisjFrame va (hr0 hr) (hf_save hva), hPre.frameDisjScratch stacks.mul hd_mul va (hf_save hva)⟩
      have h1012 : P6 va := ⟨fun hr => hPre.rDisjFrame va (hr32 hr) (hf_save hva), hPre.frameDisjScratch stacks.mul hd_mul va (hf_save hva)⟩
      have h1214 : P7 va := ⟨fun hr => hPre.rDisjFrame va (hr0 hr) (hf_save hva), hPre.frameDisjScratch stacks.norm hd_norm va (hf_save hva)⟩
      have h1416 : P8 va := ⟨fun hr => hPre.rDisjFrame va (hr32 hr) (hf_save hva), hPre.frameDisjScratch stacks.norm hd_norm va (hf_save hva)⟩
      rw [hAg1416 va ⟨hu, h1416⟩, hAg1214 va ⟨hu, h1214⟩, hAg1012 va ⟨hu, h1012⟩, hAg810 va ⟨hu, h810⟩,
          hAg68 va ⟨hu, h68⟩, hAg46 va ⟨hu, h46⟩, hAg34 va ⟨hu, h34⟩, hAg23 va ⟨hu, h23⟩, hAg12 va ⟨hu, h12⟩]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hAg1_16 _ ⟨j, by omega, rfl⟩]; exact hFr1.1 j hj
    · rw [hAg1_16 _ ⟨16 + j, by omega, bv_sub_add sp0 (frame := 32) (bv_sub32_add16 sp0) j⟩]; exact hFr1.2 j hj
  -- Block 8 + RET: PC 31 -> retPC
  obtain ⟨n8, t, r8, hAtRet, hspRet, ht19, ht20, ht29, ht30, ht21, hAg16t⟩ :=
    aff_b8_ret_summary good det hCode hRetCode s₀ s16 hPre hg30 hW16 hsp16' hFr16 s16 hAt16 rfl
  -- Final assembly + ctGejToAffine_chain!
  refine ⟨n0 + nc1 + n1 + nc2 + n2 + nc3 + n3 + nc4 + n4 + nc5 + n5 + nc6 + n6 + nc7 + n7 + nc8 + n8, t,
    (((((((((((((((r0.append rc1).append r1).append rc2).append r2).append rc3).append r3).append rc4).append r4).append rc5).append r5).append rc6).append r6).append rc7).append r7).append rc8).append r8,
    hAtRet, ?_, ?_, ?_⟩
  · have hChain := ctGejToAffine_chain (FL := FL) hc a zinv z2 z3 rx0 ry0 rx ry
      hzinv0 hzinv1 hz2 hz3 hrx0 hry0 hrx_c hrx_m hry_c hry_m
    refine ⟨{ x := rx, y := ry, inf := infVal }, ?_, ⟨hrx_c, hry_c⟩, hChain.1⟩
    exact ⟨feMemAt_of_memAgree_all hRx_16 hAg16t (fun va h => hUnt_r va (hr0 h)),
           feMemAt_of_memAgree_all hRy_16 hAg16t (fun va h => hUnt_r va (hr32 h)),
           word64At_of_memAgree_all hRInf_16 hAg16t (fun va h => hUnt_r va (hr64 h))⟩
  · refine ⟨?_, hspRet⟩
    intro i hlo hhi
    by_cases h19 : i = 19; · subst h19; exact ht19
    by_cases h20 : i = 20; · subst h20; exact ht20
    by_cases h29 : i = 29; · subst h29; exact ht29
    by_cases h30 : i = 30; · subst h30; exact ht30
    have h21 : 21 ≤ i := by omega
    have h28 : i ≤ 28 := by omega
    have h29le : i ≤ 29 := by omega
    exact (ht21 i h21 h28).trans ((hs16_cs i hlo h29le).trans ((hs15_cs i hlo h29le).trans
      ((hs14_cs i hlo h29le).trans ((hs13_cs i hlo h29le).trans ((hs12_cs i hlo h29le).trans
      ((hs11_cs i hlo h29le).trans ((hs10_cs i hlo h29le).trans ((hs9_cs i hlo h29le).trans
      ((hs8_cs i hlo h29le).trans ((hs7_cs i hlo h29le).trans ((hs6_cs i hlo h29le).trans
      ((hs5_cs i hlo h29le).trans ((hs4_cs i hlo h29le).trans ((hs3_cs i hlo h29le).trans
      ((hs2_cs i hlo h29le).trans (hs1_21 i h21 h28))))))))))))))))
  · intro va hP
    have hu := hP_unt va hP
    have hNotR := hP_r va hP
    have hNotStk := hP_stk va hP
    have hNotFr : ¬ InRange (sp0 - 128#64) 128 va := fun h => hNotStk (hPre.stackSplit va h)
    have hNotScr : ∀ d ≤ maxD, ¬ InStackScratch (sp0 - 128#64) d va := fun d hd h => hNotStk (hPre.scratchSplit d hd va h)
    rw [hAg16t va hu,
        hAg1416 va ⟨hu, fun h => hNotR (hr32 h), hNotScr stacks.norm hd_norm⟩,
        hAg1214 va ⟨hu, fun h => hNotR (hr0 h), hNotScr stacks.norm hd_norm⟩,
        hAg1012 va ⟨hu, fun h => hNotR (hr32 h), hNotScr stacks.mul hd_mul⟩,
        hAg810  va ⟨hu, fun h => hNotR (hr0 h), hNotScr stacks.mul hd_mul⟩,
        hAg68   va ⟨hu, fun h => hNotFr (hf_z3 h), hNotScr stacks.mul hd_mul⟩,
        hAg46   va ⟨hu, fun h => hNotFr (hf_z2 h), hNotScr stacks.sqr hd_sqr⟩,
        hAg34   va ⟨hu, fun h => hNotFr (hf_zinv h), hNotScr stacks.inv hd_inv⟩,
        hAg23   va ⟨hu, fun h => hNotR (hr64 h)⟩,
        hAg12   va ⟨hu, hNotScr stacks.isZero hd_iz⟩,
        hAg01   va ⟨hu, fun h => hNotFr (hf_save h)⟩]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
