/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejCmovBlocks

/-!
# Binary→Math Functional Proof: `ct_gej_cmov` (20 words)

Proves that the compiled AArch64 code of `ct_gej_cmov` (`CtGejCmovBlocks.block0..block3`,
3 linked `bl ct_fe_cmov` sites at indices 7, 11, 15, and `ret` at index 19) inhabits
`GejCmovCalleeContract` with stack depth `48 + feCmovStack`.

Structured via opaque per-block summaries (`b0_summary`, `b1_summary`, `b2_summary`,
`b3_ret_summary`) so each block elaborates and kernel-checks in seconds.

Standard 3 axioms only.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejCmov
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejCmovBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore SveV1Closed.step_StepFacts

/-! ## Entry Precondition & 48-Byte Frame Invariant -/

/-- Saved callee-save slots in the 48-byte `ct_gej_cmov` stack frame `[sp0 - 48, sp0)`. -/
def Frame48Saved (s : State) (sp0 x29 x30 x21 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 48#64 + BitVec.ofNat 64 j) =
    some ((SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 8, el0ReadByte? s (sp0 - 32#64 + BitVec.ofNat 64 j) =
    some (x21.extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 16#64 + BitVec.ofNat 64 j) =
    some ((SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

/-- Total-correctness entry precondition for `ct_gej_cmov` (`48 + feCmovStack` stack bytes). -/
structure GejCmovPre (E : Env) (feCmovStack : Nat)
    (feCmovPre : BitVec 64 → BitVec 64 → State → Prop)
    (rPtr aPtr : BitVec 64) (s₀ : State) : Prop where
  spAlign : (s₀.regs.SP_EL0 != ArmFull.Functions.Align_bits s₀.regs.SP_EL0 16) = false
  sp48Align : ((s₀.regs.SP_EL0 - 48#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 48#64) 16) = false
  spGe48 : 48 ≤ s₀.regs.SP_EL0.toNat
  spLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wr0 : WriteOK E s₀ (s₀.regs.SP_EL0 - 48#64) 16
  al0 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 48#64) 16 = true
  wr1 : WriteOK E s₀ (s₀.regs.SP_EL0 - 32#64) 8
  al1 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 32#64) 8 = true
  wr4 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 16#64) 16
  al4 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 16#64) 8 = true
  frameNormal : ∀ j < 48,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 j)
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  aLow : aPtr.toNat + 96 ≤ 2 ^ 55
  rDisjFrame : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 48#64) 48
  aDisjFrame : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 48#64) 48
  rDisjScratch : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 48#64 - BitVec.ofNat 64 feCmovStack) feCmovStack
  aDisjScratch : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 48#64 - BitVec.ofNat 64 feCmovStack) feCmovStack
  frameDisjScratch : DisjointRange (s₀.regs.SP_EL0 - 48#64) 48
    (s₀.regs.SP_EL0 - 48#64 - BitVec.ofNat 64 feCmovStack) feCmovStack
  rNoOverlapA : DisjointRange rPtr 96 aPtr 96 ∨ rPtr = aPtr
  fePreCalls : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 48#64 →
    feCmovPre rPtr aPtr s ∧
    feCmovPre (rPtr + 32#64) (aPtr + 32#64) s ∧
    feCmovPre (rPtr + 64#64) (aPtr + 64#64) s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 48#64) 48 va →
    InStackScratch s₀.regs.SP_EL0 (48 + feCmovStack) va
  scratchSplit : ∀ va, InStackScratch (s₀.regs.SP_EL0 - 48#64) feCmovStack va →
    InStackScratch s₀.regs.SP_EL0 (48 + feCmovStack) va

private theorem stpPre_off_m48 :
    LoadStore.StpPre.offset (⟨1, 122, 30, 31, 29⟩) = (0#64 - 48#64) := by decide
private theorem strU_off_16 :
    LoadStore.StrImmU.offset (⟨1, 2, 31, 21⟩) = 16#64 := by decide
private theorem strU_dbytes_8 :
    IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 2, 31, 21⟩)) = 8 := by decide
private theorem stpOff_off_32 :
    LoadStore.StpOffset.offset (⟨1, 4, 19, 31, 20⟩) = 32#64 := by decide
private theorem ldpOff_off_32 :
    LoadStore.LdpOffset.offset (⟨1, 4, 19, 31, 20⟩) = 32#64 := by decide
private theorem ldrU_off_16 :
    LoadStore.LdrImmU.offset (⟨1, 2, 31, 21⟩) = 16#64 := by decide
private theorem ldrU_dbytes_8 :
    IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 21⟩)) = 8 := by decide
private theorem ldpPost_off_48 :
    LoadStore.LdpPost.offset (⟨1, 6, 30, 31, 29⟩) = 48#64 := by decide

private theorem bv_sub48_add (sp : BitVec 64) {k m : Nat}
    (hk : sp - 48#64 + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 m) (j : Nat) :
    sp - BitVec.ofNat 64 m + BitVec.ofNat 64 j = sp - 48#64 + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hk]

/-! ## Opaque Per-Block Summaries -/

private theorem b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr flag : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : GejCmovPre E feCmovStack feCmovPre rPtr aPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hg2 : gprAt s₀ 2 = flag) :
    Contract E (pcAt base 0) (pcAt base 7) (fun s => s = s₀)
      (fun s1 =>
        Walks (seeReset s₀) (seeReset s1) ∧
        s1.regs.SP_EL0 = s₀.regs.SP_EL0 - 48#64 ∧
        gprAt s1 0 = rPtr ∧ gprAt s1 1 = aPtr ∧ gprAt s1 2 = flag ∧
        gprAt s1 19 = flag ∧ gprAt s1 20 = aPtr ∧ gprAt s1 21 = rPtr ∧
        (∀ i, 22 ≤ i → i ≤ 28 → gprAt s1 i = gprAt s₀ i) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 48#64) 48 q) s₀ s1 ∧
        Frame48Saved s1 s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)) := by
  intro s hAt hsEq; subst s
  let g0 := s₀.regs.gpr
  let sp0 := s₀.regs.SP_EL0
  let V0 : Bytes := el0ReadByte? (seeReset s₀)
  have hSt0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hg2' : g0[2] = flag := by rw [← gprAt_eq_getElem (by decide)]; exact hg2
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 48#64 := by
    unfold b0_sp_1; rw [stpPre_off_m48]; bv_omega
  have hsp1_align : stackOK (b0_sp_1 base g0 sp0 none V0) 31#5 := by
    intro _; rw [hsp1_eq]; exact hPre.sp48Align
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨hPre.spAlign, ?_, ?_, ?_, ?_, hsp1_align, ?_, ?_, hsp1_align⟩
    · rw [stpPre_off_m48, show sp0 + (0#64 - 48#64) = sp0 - 48#64 by bv_omega]; exact hPre.wr0
    · rw [stpPre_off_m48, show sp0 + (0#64 - 48#64) = sp0 - 48#64 by bv_omega]; exact hPre.al0
    · rw [baseOf_sp, strU_off_16, strU_dbytes_8, hsp1_eq,
          show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega]; exact hPre.wr1
    · rw [baseOf_sp, strU_off_16, strU_dbytes_8, hsp1_eq,
          show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega]; exact hPre.al1
    · rw [baseOf_sp, stpOff_off_32, hsp1_eq,
          show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega]; exact hPre.wr4
    · rw [baseOf_sp, stpOff_off_32, hsp1_eq,
          show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega]; exact hPre.al4
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hSt0
  dsimp only [atSnap, block0_out] at hSt1
  have hspGe : 48 ≤ sp0.toNat := hPre.spGe48
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub48 : (sp0 - 48#64).toNat = sp0.toNat - 48 := sp_sub_toNat hspGe
  have hsub32 : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hsub16 : (sp0 - 16#64).toNat = sp0.toNat - 16 := sp_sub_toNat (by omega)
  have h4_0 : (b0_g_4 base g0 sp0 none V0)[0] = rPtr := by
    unfold b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
  have h4_1 : (b0_g_4 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
  have h4_2 : (b0_g_4 base g0 sp0 none V0)[2] = flag := by
    unfold b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), hg2']
  have h4_21 : (b0_g_4 base g0 sp0 none V0)[21] = rPtr := by
    unfold b0_g_4; generalize hg3 : b0_g_3 base g0 sp0 none V0 = g3
    have h3_0 : g3[0] = rPtr := by
      rw [← hg3]; unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g3 0 21 (by decide)]; exact h3_0
  have h6_19 : (b0_g_6 base g0 sp0 none V0)[19] = flag := by
    unfold b0_g_6; generalize hg4 : b0_g_4 base g0 sp0 none V0 = g4; rw [hg4] at h4_2
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g4 2 19 (by decide)]; exact h4_2
  have h7_20 : (b0_g_7 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_7; generalize hg6 : b0_g_6 base g0 sp0 none V0 = g6
    have h6_1 : g6[1] = aPtr := by
      rw [← hg6]; unfold b0_g_6
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_1]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g6 1 20 (by decide)]; exact h6_1
  refine ⟨n0, s1, r0, hAt1, hSt1.1, hSt1.2.2.1.trans hsp1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h4_0]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h4_1]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h4_2]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_7
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h6_19]
  · rw [gprAt_of_atState hSt1 (by decide)]; exact h7_20
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h4_21]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
    unfold b0_g_7 b0_g_6 b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 1, 0, 31, 20⟩).Rd.toNat = 20 by decide]; omega),
        getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 2, 0, 31, 19⟩).Rd.toNat = 19 by decide]; omega),
        getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 21⟩).Rd.toNat = 21 by decide]; omega),
        getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q ⟨hu, hq⟩
    rw [el0ReadByte_of_atState hSt1 hu, el0ReadByte_of_atState hSt0 hu]
    change ¬ InRange (sp0 - 48#64) 48 q at hq
    have hq0 : ¬ InRange (sp0 - 48#64) 16 q := fun ⟨j, hj, h⟩ => hq ⟨j, by omega, h⟩
    have hq1 : ¬ InRange (sp0 - 32#64) 8 q := fun ⟨j, hj, h⟩ =>
      hq ⟨16 + j, by omega, h.trans (bv_sub48_add sp0 (show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega) j)⟩
    have hq4 : ¬ InRange (sp0 - 16#64) 16 q := fun ⟨j, hj, h⟩ =>
      hq ⟨32 + j, by omega, h.trans (bv_sub48_add sp0 (show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega) j)⟩
    unfold b0_V_5 b0_V_2 b0_V_1
    rw [baseOf_sp, baseOf_sp, stpPre_off_m48, strU_off_16, strU_dbytes_8, stpOff_off_32, hsp1_eq]
    rw [show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega,
        show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega,
        show sp0 + (0#64 - 48#64) = sp0 - 48#64 by bv_omega]
    rw [patch_outside hq4, patch_outside hq1, patch_outside hq0]
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hu : Untagged (sp0 - 48#64 + BitVec.ofNat 64 j) :=
        untagged_of_inRange (base := sp0 - 48#64) (n := 48) (by rw [hsub48]; omega) ⟨j, by omega, rfl⟩
      rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
      have hq1 : ¬ InRange (sp0 - 32#64) 8 (sp0 - 48#64 + BitVec.ofNat 64 j) := by
        intro ⟨k, hk, heq⟩; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; rw [hsub48, hsub32] at this; omega
      have hq4 : ¬ InRange (sp0 - 16#64) 16 (sp0 - 48#64 + BitVec.ofNat 64 j) := by
        intro ⟨k, hk, heq⟩; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; rw [hsub48, hsub16] at this; omega
      unfold b0_V_5 b0_V_2 b0_V_1
      rw [baseOf_sp, baseOf_sp, stpPre_off_m48, strU_off_16, strU_dbytes_8, stpOff_off_32, hsp1_eq]
      rw [show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega,
          show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega,
          show sp0 + (0#64 - 48#64) = sp0 - 48#64 by bv_omega]
      rw [patch_outside hq4, patch_outside hq1, patch_inside hj (by decide),
          storeData_64_onGpr g0 29#5 (by decide), storeData_64_onGpr g0 30#5 (by decide), stpLE_eq_pair16]
      rfl
    · intro j hj
      have hu : Untagged (sp0 - 32#64 + BitVec.ofNat 64 j) :=
        untagged_of_inRange (base := sp0 - 32#64) (n := 8) (by rw [hsub32]; omega) ⟨j, by omega, rfl⟩
      rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide)]
      have hq4 : ¬ InRange (sp0 - 16#64) 16 (sp0 - 32#64 + BitVec.ofNat 64 j) := by
        intro ⟨k, hk, heq⟩; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; rw [hsub32, hsub16] at this; omega
      unfold b0_V_5 b0_V_2
      rw [baseOf_sp, baseOf_sp, strU_off_16, strU_dbytes_8, stpOff_off_32, hsp1_eq]
      rw [show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega,
          show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega]
      rw [patch_outside hq4, patch_inside hj (by decide)]
      change some ((Sail.BitVec.castWidth (m := 64) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21#5 (KitL1.onGpr g0))).extractLsb' (8 * j) 8) = _
      rw [storeData_64_onGpr g0 21#5 (by decide)]; rfl
    · intro j hj
      have hu : Untagged (sp0 - 16#64 + BitVec.ofNat 64 j) :=
        untagged_of_inRange (base := sp0 - 16#64) (n := 16) (by rw [hsub16]; omega) ⟨j, by omega, rfl⟩
      rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
      unfold b0_V_5
      rw [baseOf_sp, stpOff_off_32, hsp1_eq, show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega]
      rw [patch_inside hj (by decide), storeData_64_onGpr _ 20#5 (by decide),
          storeData_64_onGpr _ 19#5 (by decide), stpLE_eq_pair16]
      have hg4_20 : (b0_g_4 base g0 sp0 none V0)[(20#5).toNat] = g0[20] := by
        unfold b0_g_4 b0_g_3
        rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
      have hg4_19 : (b0_g_4 base g0 sp0 none V0)[(19#5).toNat] = g0[19] := by
        unfold b0_g_4 b0_g_3
        rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
      rw [hg4_20, hg4_19]; rfl

private theorem b1_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr flag : BitVec 64} (hCode : CodeAt E base) (s₀ s2 : State)
    (hW2 : Walks (seeReset s₀) (seeReset s2))
    (h19 : gprAt s2 19 = flag) (h20 : gprAt s2 20 = aPtr) (h21 : gprAt s2 21 = rPtr) :
    Contract E (pcAt base 8) (pcAt base 11) (fun s => s = s2)
      (fun s3 =>
        Walks (seeReset s₀) (seeReset s3) ∧
        s3.regs.SP_EL0 = s2.regs.SP_EL0 ∧
        gprAt s3 0 = rPtr + 32#64 ∧ gprAt s3 1 = aPtr + 32#64 ∧ gprAt s3 2 = flag ∧
        (∀ i, 19 ≤ i → i ≤ 28 → gprAt s3 i = gprAt s2 i) ∧
        MemAgreeOn (fun q => Untagged q) s2 s3) := by
  intro s hAt hsEq; subst s
  let g2 := s2.regs.gpr; let sp2 := s2.regs.SP_EL0; let V2 := el0ReadByte? (seeReset s2)
  have hSt2 : atState s₀ g2 sp2 none V2 s2 := atState_of_walk hW2
  have hg19 : g2[19] = flag := by rw [← gprAt_eq_getElem (by decide)]; exact h19
  have hg20 : g2[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  have hg21 : g2[21] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h21
  obtain ⟨n1, s3, r1, hAt3, hSt3⟩ := block1 E good det s₀ base g2 sp2 none V2 hCode ⟨trivial⟩ s2 hAt hSt2
  dsimp only [atSnap, block1_out] at hSt3
  have h9_0 : (b1_g_9 base g2 sp2 none V2)[0] = rPtr + 32#64 := by
    unfold b1_g_9
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 8) sp2 g2 0 21 32 (by decide)]
    exact congrArg (· + 32#64) hg21
  have h9_20 : (b1_g_9 base g2 sp2 none V2)[20] = aPtr := by
    unfold b1_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  have h10_1 : (b1_g_10 base g2 sp2 none V2)[1] = aPtr + 32#64 := by
    unfold b1_g_10; generalize hg9 : b1_g_9 base g2 sp2 none V2 = g9; rw [hg9] at h9_20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 9) sp2 g9 1 20 32 (by decide)]
    exact congrArg (· + 32#64) h9_20
  have h10_19 : (b1_g_10 base g2 sp2 none V2)[19] = flag := by
    unfold b1_g_10 b1_g_9
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  refine ⟨n1, s3, r1, hAt3, hSt3.1, hSt3.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt3 (by decide)]; unfold b1_g_11 b1_g_10
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h9_0]
  · rw [gprAt_of_atState hSt3 (by decide)]; unfold b1_g_11
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h10_1]
  · rw [gprAt_of_atState hSt3 (by decide)]; unfold b1_g_11
    generalize hg10 : b1_g_10 base g2 sp2 none V2 = g10; rw [hg10] at h10_19
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g10 19 2 (by decide)]; exact h10_19
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt3 hi, gprAt_eq_getElem hi]
    unfold b1_g_11 b1_g_10 b1_g_9
    rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 19, 0, 31, 2⟩).Rd.toNat = 2 by decide]; omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt3 hu, el0ReadByte_of_atState hSt2 hu]

private theorem b2_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr flag : BitVec 64} (hCode : CodeAt E base) (s₀ s4 : State)
    (hW4 : Walks (seeReset s₀) (seeReset s4))
    (h19 : gprAt s4 19 = flag) (h20 : gprAt s4 20 = aPtr) (h21 : gprAt s4 21 = rPtr) :
    Contract E (pcAt base 12) (pcAt base 15) (fun s => s = s4)
      (fun s5 =>
        Walks (seeReset s₀) (seeReset s5) ∧
        s5.regs.SP_EL0 = s4.regs.SP_EL0 ∧
        gprAt s5 0 = rPtr + 64#64 ∧ gprAt s5 1 = aPtr + 64#64 ∧ gprAt s5 2 = flag ∧
        (∀ i, 19 ≤ i → i ≤ 28 → gprAt s5 i = gprAt s4 i) ∧
        MemAgreeOn (fun q => Untagged q) s4 s5) := by
  intro s hAt hsEq; subst s
  let g4 := s4.regs.gpr; let sp4 := s4.regs.SP_EL0; let V4 := el0ReadByte? (seeReset s4)
  have hSt4 : atState s₀ g4 sp4 none V4 s4 := atState_of_walk hW4
  have hg19 : g4[19] = flag := by rw [← gprAt_eq_getElem (by decide)]; exact h19
  have hg20 : g4[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h20
  have hg21 : g4[21] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact h21
  obtain ⟨n2, s5, r2, hAt5, hSt5⟩ := block2 E good det s₀ base g4 sp4 none V4 hCode ⟨trivial⟩ s4 hAt hSt4
  dsimp only [atSnap, block2_out] at hSt5
  have h13_0 : (b2_g_13 base g4 sp4 none V4)[0] = rPtr + 64#64 := by
    unfold b2_g_13
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 12) sp4 g4 0 21 64 (by decide)]
    exact congrArg (· + 64#64) hg21
  have h13_20 : (b2_g_13 base g4 sp4 none V4)[20] = aPtr := by
    unfold b2_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  have h14_1 : (b2_g_14 base g4 sp4 none V4)[1] = aPtr + 64#64 := by
    unfold b2_g_14; generalize hg13 : b2_g_13 base g4 sp4 none V4 = g13; rw [hg13] at h13_20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 13) sp4 g13 1 20 64 (by decide)]
    exact congrArg (· + 64#64) h13_20
  have h14_19 : (b2_g_14 base g4 sp4 none V4)[19] = flag := by
    unfold b2_g_14 b2_g_13
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  refine ⟨n2, s5, r2, hAt5, hSt5.1, hSt5.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt5 (by decide)]; unfold b2_g_15 b2_g_14
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h13_0]
  · rw [gprAt_of_atState hSt5 (by decide)]; unfold b2_g_15
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h14_1]
  · rw [gprAt_of_atState hSt5 (by decide)]; unfold b2_g_15
    generalize hg14 : b2_g_14 base g4 sp4 none V4 = g14; rw [hg14] at h14_19
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g14 19 2 (by decide)]; exact h14_19
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt5 hi, gprAt_eq_getElem hi]
    unfold b2_g_15 b2_g_14 b2_g_13
    rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 19, 0, 31, 2⟩).Rd.toNat = 2 by decide]; omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hSt5 hu, el0ReadByte_of_atState hSt4 hu]

private theorem b3_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr retPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 19) 0xd65f03c0#32) (s₀ s6 : State)
    (hPre : GejCmovPre E feCmovStack feCmovPre rPtr aPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hW6 : Walks (seeReset s₀) (seeReset s6))
    (hsp6 : s6.regs.SP_EL0 = s₀.regs.SP_EL0 - 48#64)
    (hFrame : Frame48Saved s6 s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)) :
    Contract E (pcAt base 16) retPC (fun s => s = s6)
      (fun t =>
        t.regs.SP_EL0 = s₀.regs.SP_EL0 ∧
        gprAt t 19 = gprAt s₀ 19 ∧ gprAt t 20 = gprAt s₀ 20 ∧ gprAt t 21 = gprAt s₀ 21 ∧
        gprAt t 29 = gprAt s₀ 29 ∧ gprAt t 30 = gprAt s₀ 30 ∧
        (∀ i, 22 ≤ i → i ≤ 28 → gprAt t i = gprAt s6 i) ∧
        MemAgreeOn (fun q => Untagged q) s6 t) := by
  intro s hAt hsEq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g6 := s6.regs.gpr; let V6 := el0ReadByte? (seeReset s6)
  have hSt6 : atState s₀ g6 (sp0 - 48#64) none V6 s6 := by rw [← hsp6]; exact atState_of_walk hW6
  have hspGe : 48 ≤ sp0.toNat := hPre.spGe48
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub48 : (sp0 - 48#64).toNat = sp0.toNat - 48 := sp_sub_toNat hspGe
  have hsub32 : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hsub16 : (sp0 - 16#64).toNat = sp0.toNat - 16 := sp_sub_toNat (by omega)
  have hOk3 : Block3Ok E s₀ base g6 (sp0 - 48#64) none V6 g0[20] g0[19] g0[21] g0[29] g0[30] := by
    have hsp6_al : ((sp0 - 48#64) != ArmFull.Functions.Align_bits (sp0 - 48#64) 16) = false := hPre.sp48Align
    have hFr1' : ∀ j < 16, el0ReadByte? s6 (sp0 - 48#64 + BitVec.ofNat 64 j) =
        some ((SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8) := by
      intro j hj; have h := hFrame.1 j hj
      rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    have hFr2' : ∀ j < 8, el0ReadByte? s6 (sp0 - 32#64 + BitVec.ofNat 64 j) =
        some (g0[21].extractLsb' (8 * j) 8) := by
      intro j hj; have h := hFrame.2.1 j hj
      rw [gprAt_eq_getElem (by decide)] at h; exact h
    have hFr3' : ∀ j < 16, el0ReadByte? s6 (sp0 - 16#64 + BitVec.ofNat 64 j) =
        some ((SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8) := by
      intro j hj; have h := hFrame.2.2 j hj
      rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    refine ⟨?_, fun _ => hsp6_al, ?_, ?_, fun _ => hsp6_al, hsp6_al, ?_⟩
    · rw [baseOf_sp, ldpOff_off_32, show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega]
      refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hsub16]; omega⟩
      · dsimp only [V6]; rw [el0ReadByte_seeReset]; exact hFr3' j hj
      · have heq : sp0 - 16#64 + BitVec.ofNat 64 j = s₀.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 (32 + j) :=
          bv_sub48_add sp0 (show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega) j
        rw [heq]; exact hPre.frameNormal (32 + j) (by omega)
    · rw [baseOf_sp, ldrU_off_16, show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega]
      change ReadOK s₀ V6 (sp0 - 32#64) 8 g0[21]
      refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hsub32]; omega⟩
      · dsimp only [V6]; rw [el0ReadByte_seeReset]; exact hFr2' j hj
      · have heq : sp0 - 32#64 + BitVec.ofNat 64 j = s₀.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 (16 + j) :=
          bv_sub48_add sp0 (show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega) j
        rw [heq]; exact hPre.frameNormal (16 + j) (by omega)
    · rw [baseOf_sp, ldrU_off_16, ldrU_dbytes_8, show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega]
      exact hPre.al1
    · refine ⟨fun j hj => ?_, fun j hj => hPre.frameNormal j (by omega), by rw [hsub48]; omega⟩
      dsimp only [V6]; rw [el0ReadByte_seeReset]; exact hFr1' j hj
  obtain ⟨n3, s7, r3, hAt7, hSt7⟩ :=
    block3 E good det s₀ base g6 (sp0 - 48#64) none V6 g0[20] g0[19] g0[21] g0[29] g0[30] hCode hOk3 s6 hAt hSt6
  dsimp only [atSnap, block3_out] at hSt7
  obtain ⟨retW, hRetMem⟩ := hPre.retMapped
  rw [hg30] at hRetMem
  have hlr7 : (b3_g_19 base g6 (sp0 - 48#64) none V6 g0[20] g0[19] g0[21] g0[29] g0[30])[30] = retPC := by
    unfold b3_g_19; rw [getElem_setIfInBounds_eq _ (by decide), ← gprAt_eq_getElem (by decide)]; exact hg30
  have cRet := stepRetSnap good det hRetCode hRetMem hlr7
    (s₀ := s₀) (g := b3_g_19 base g6 (sp0 - 48#64) none V6 g0[20] g0[19] g0[21] g0[29] g0[30])
    (sp := b3_sp_19 base g6 (sp0 - 48#64) none V6 g0[20] g0[19] g0[21] g0[29] g0[30])
    (fl := none) (V := V6)
  obtain ⟨nret, t, rret, hAtRet, hStRet⟩ := cRet s7 hAt7 hSt7
  refine ⟨n3 + nret, t, r3.append rret, hAtRet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStRet.2.2.1]; unfold b3_sp_19; rw [ldpPost_off_48]; dsimp only [sp0]; bv_omega
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b3_g_19 b3_g_18 b3_g_17
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b3_g_19 b3_g_18 b3_g_17
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b3_g_19 b3_g_18
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id g0[21]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b3_g_19
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
  · rw [gprAt_of_atState hStRet (by decide), gprAt_eq_getElem (by decide)]
    unfold b3_g_19; rw [getElem_setIfInBounds_eq _ (by decide)]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    unfold b3_g_19 b3_g_18 b3_g_17
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega)]
  · intro q hu; rw [el0ReadByte_of_atState hStRet hu, el0ReadByte_of_atState hSt6 hu]

/-! ## Helper: Call `ct_fe_cmov` From Any Opaque Pre-Call State -/

private theorem call_fe_cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC feCmovPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC feCmovPC)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre)
    (s₀ s_entry : State) (dstPtr srcPtr flag : BitVec 64) (dst src : Limbs4)
    (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hDstLow : dstPtr.toNat + 32 ≤ 2 ^ 55) (hSrcLow : srcPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_dst : ∀ va, P va → ¬ InRange dstPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 feCmovStack va)
    (hFePre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → feCmovPre dstPtr srcPtr s_pre)
    (h0 : gprAt s_entry 0 = dstPtr) (h1 : gprAt s_entry 1 = srcPtr) (h2 : gprAt s_entry 2 = flag)
    (hDst : FeMemAt s_entry dstPtr dst) (hSrc : FeMemAt s_entry srcPtr src) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        FeMemAt t dstPtr (feCmovVal dst src flag) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 28 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      FeMemAt t dstPtr (feCmovVal dst src flag) ∧
      CalleeSavedEq s_pre t ∧
      MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hDst' : FeMemAt s_pre dstPtr dst :=
        feMemAt_of_memAgree_all hDst hagree (fun va h => untagged_of_inRange hDstLow h)
      have hSrc' : FeMemAt s_pre srcPtr src :=
        feMemAt_of_memAgree_all hSrc hagree (fun va h => untagged_of_inRange hSrcLow h)
      have hc := hFeCmov s_pre (callPC + 4#64) dstPtr srcPtr flag dst src (fun q => Untagged q ∧ P q) (fun _ h => h.1)
        (fun q h => hP_dst q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hFePre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hDst', hSrc'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hFe, hCS, hMem⟩, hWt⟩ :=
    cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hFe, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi
    have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega),
        ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩
    rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

/-! ## Main Theorem: `ct_gej_cmov` Inhabits `GejCmovCalleeContract` -/

/-- End-to-end binary→math soundness of `ct_gej_cmov` (20 words, `entry -> retPC`). -/
theorem ct_gej_cmov_contract
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base feCmovPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 19) 0xd65f03c0#32)
    (hBl7  : BlSite E (pcAt base 7) feCmovPC)
    (hBl11 : BlSite E (pcAt base 11) feCmovPC)
    (hBl15 : BlSite E (pcAt base 15) feCmovPC)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre) :
    ∀ (s₀ : State) (retPC rPtr aPtr flag : BitVec 64) (r a : GejVal) (P : BitVec 64 → Prop),
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (48 + feCmovStack) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          GejCmovPre E feCmovStack feCmovPre rPtr aPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = flag ∧
          gprAt s 30 = retPC ∧
          GejMemAt s rPtr r ∧ GejMemAt s aPtr a)
        (fun t =>
          GejMemAt t rPtr (gejCmovVal r a flag) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC rPtr aPtr flag r a P hP_unt hP_r hP_stk
  intro s hAt ⟨hsEq, hPre, hg0, hg1, hg2, hg30, hGejR, hGejA⟩
  subst s
  let sp0 := s₀.regs.SP_EL0
  have hspGe : 48 ≤ sp0.toNat := hPre.spGe48
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub48 : (sp0 - 48#64).toNat = sp0.toNat - 48 := sp_sub_toNat hspGe
  have hUnt_r : ∀ va, InRange rPtr 96 va → Untagged va := fun _ h => untagged_of_inRange hPre.rLow h
  have hUnt_a : ∀ va, InRange aPtr 96 va → Untagged va := fun _ h => untagged_of_inRange hPre.aLow h
  have hUnt_frame : ∀ va, InRange (sp0 - 48#64) 48 va → Untagged va := fun _ h =>
    untagged_of_inRange (base := sp0 - 48#64) (n := 48) (by rw [hsub48]; omega) h
  have hsub0 : ∀ {b q : BitVec 64}, InRange b 32 q → InRange b 96 q :=
    fun h => inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h)
  have hsub32r : ∀ {b q : BitVec 64}, InRange (b + 32#64) 32 q → InRange b 96 q :=
    fun h => inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h
  have hsub64r : ∀ {b q : BitVec 64}, InRange (b + 64#64) 32 q → InRange b 96 q :=
    fun h => inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h
  have hLowR0 : rPtr.toNat + 32 ≤ 2 ^ 55 := by have := hPre.rLow; omega
  have hLowA0 : aPtr.toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; omega
  have hLowR32 : (rPtr + 32#64).toNat + 32 ≤ 2 ^ 55 := by
    have := hPre.rLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowA32 : (aPtr + 32#64).toNat + 32 ≤ 2 ^ 55 := by
    have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowR64 : (rPtr + 64#64).toNat + 32 ≤ 2 ^ 55 := by
    have := hPre.rLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowA64 : (aPtr + 64#64).toNat + 32 ≤ 2 ^ 55 := by
    have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- Block 0: PC 0 -> 7
  obtain ⟨n0, s1, r0, hAt1, hW1, hsp1, hs1_0, hs1_1, hs1_2, hs1_19, hs1_20, hs1_21,
          hs1_22, hAg01, hFr1⟩ :=
    b0_summary good det hCode s₀ hPre hg0 hg1 hg2 s₀ hAt rfl
  have hRx_1 : FeMemAt s1 rPtr r.x := feMemAt_of_memAgree_all hGejR.1 hAg01 (fun va h =>
    ⟨hUnt_r va (hsub0 h), hPre.rDisjFrame va (hsub0 h)⟩)
  have hRy_1 : FeMemAt s1 (rPtr + 32#64) r.y := feMemAt_of_memAgree_all hGejR.2.1 hAg01 (fun va h =>
    ⟨hUnt_r va (hsub32r h), hPre.rDisjFrame va (hsub32r h)⟩)
  have hRz_1 : FeMemAt s1 (rPtr + 64#64) r.z := feMemAt_of_memAgree_all hGejR.2.2 hAg01 (fun va h =>
    ⟨hUnt_r va (hsub64r h), hPre.rDisjFrame va (hsub64r h)⟩)
  have hAx_1 : FeMemAt s1 aPtr a.x := feMemAt_of_memAgree_all hGejA.1 hAg01 (fun va h =>
    ⟨hUnt_a va (hsub0 h), hPre.aDisjFrame va (hsub0 h)⟩)
  have hAy_1 : FeMemAt s1 (aPtr + 32#64) a.y := feMemAt_of_memAgree_all hGejA.2.1 hAg01 (fun va h =>
    ⟨hUnt_a va (hsub32r h), hPre.aDisjFrame va (hsub32r h)⟩)
  have hAz_1 : FeMemAt s1 (aPtr + 64#64) a.z := feMemAt_of_memAgree_all hGejA.2.2 hAg01 (fun va h =>
    ⟨hUnt_a va (hsub64r h), hPre.aDisjFrame va (hsub64r h)⟩)
  -- Call 1 (BL 7): ct_fe_cmov(&r->x, &a->x, flag) -> PC 8
  let P1 : BitVec 64 → Prop := fun va => ¬ InRange rPtr 32 va ∧ ¬ InStackScratch (sp0 - 48#64) feCmovStack va
  have hpc8 : pcAt base 7 + 4#64 = pcAt base 8 := by simp only [pcAt]; bv_omega
  have cC1 := call_fe_cmov good det hBl7 hFeCmov s₀ s1 rPtr aPtr flag r.x a.x P1 hW1
    hLowR0 hLowA0 (fun _ h => h.1) (fun va h => by rw [hsp1]; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp1)).1)
    hs1_0 hs1_1 hs1_2 hRx_1 hAx_1
  rw [hpc8] at cC1
  obtain ⟨nc1, s2, rc1, hAt2, hW2, hRx_2, hsp2, hs2_cs, hAg12⟩ := cC1 s1 hAt1 rfl
  have hsp2' : s2.regs.SP_EL0 = sp0 - 48#64 := hsp2.trans hsp1
  have hP1_r32 : ∀ va, InRange (rPtr + 32#64) 32 va → P1 va := fun va h =>
    ⟨fun h0 => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h0) h,
     hPre.rDisjScratch va (hsub32r h)⟩
  have hP1_r64 : ∀ va, InRange (rPtr + 64#64) 32 va → P1 va := fun va h =>
    ⟨fun h0 => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 64) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h0) h,
     hPre.rDisjScratch va (hsub64r h)⟩
  have hP1_a32 : ∀ va, InRange (aPtr + 32#64) 32 va → P1 va := fun va h =>
    ⟨fun h0 => by
      rcases hPre.rNoOverlapA with hd | rfl
      · exact hd va (hsub0 h0) (hsub32r h)
      · exact range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32)
          (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h0) h,
     hPre.aDisjScratch va (hsub32r h)⟩
  have hP1_a64 : ∀ va, InRange (aPtr + 64#64) 32 va → P1 va := fun va h =>
    ⟨fun h0 => by
      rcases hPre.rNoOverlapA with hd | rfl
      · exact hd va (hsub0 h0) (hsub64r h)
      · exact range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 64) (len2 := 32)
          (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h0) h,
     hPre.aDisjScratch va (hsub64r h)⟩
  have hP1_fr : ∀ va, InRange (sp0 - 48#64) 48 va → P1 va := fun va h =>
    ⟨fun h0 => hPre.rDisjFrame va (hsub0 h0) h, hPre.frameDisjScratch va h⟩
  have hRy_2 := feMemAt_of_memAgree_all hRy_1 hAg12 (fun va h => ⟨hUnt_r va (hsub32r h), hP1_r32 va h⟩)
  have hRz_2 := feMemAt_of_memAgree_all hRz_1 hAg12 (fun va h => ⟨hUnt_r va (hsub64r h), hP1_r64 va h⟩)
  have hAy_2 := feMemAt_of_memAgree_all hAy_1 hAg12 (fun va h => ⟨hUnt_a va (hsub32r h), hP1_a32 va h⟩)
  have hAz_2 := feMemAt_of_memAgree_all hAz_1 hAg12 (fun va h => ⟨hUnt_a va (hsub64r h), hP1_a64 va h⟩)
  -- Block 1: PC 8 -> 11
  obtain ⟨n1, s3, r1, hAt3, hW3, hsp3, hs3_0, hs3_1, hs3_2, hs3_cs, hAg23⟩ :=
    b1_summary good det hCode s₀ s2 hW2
      ((hs2_cs 19 (by omega) (by omega)).trans hs1_19)
      ((hs2_cs 20 (by omega) (by omega)).trans hs1_20)
      ((hs2_cs 21 (by omega) (by omega)).trans hs1_21) s2 hAt2 rfl
  have hsp3' : s3.regs.SP_EL0 = sp0 - 48#64 := hsp3.trans hsp2'
  have hRy_3 := feMemAt_of_memAgree_all hRy_2 hAg23 (fun va h => hUnt_r va (hsub32r h))
  have hAy_3 := feMemAt_of_memAgree_all hAy_2 hAg23 (fun va h => hUnt_a va (hsub32r h))
  -- Call 2 (BL 11): ct_fe_cmov(&r->y, &a->y, flag) -> PC 12
  let P2 : BitVec 64 → Prop := fun va => ¬ InRange (rPtr + 32#64) 32 va ∧ ¬ InStackScratch (sp0 - 48#64) feCmovStack va
  have hpc12 : pcAt base 11 + 4#64 = pcAt base 12 := by simp only [pcAt]; bv_omega
  have cC2 := call_fe_cmov good det hBl11 hFeCmov s₀ s3 (rPtr + 32#64) (aPtr + 32#64) flag r.y a.y P2 hW3
    hLowR32 hLowA32 (fun _ h => h.1) (fun va h => by rw [hsp3']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp3')).2.1)
    hs3_0 hs3_1 hs3_2 hRy_3 hAy_3
  rw [hpc12] at cC2
  obtain ⟨nc2, s4, rc2, hAt4, hW4, hRy_4, hsp4, hs4_cs, hAg34⟩ := cC2 s3 hAt3 rfl
  have hsp4' : s4.regs.SP_EL0 = sp0 - 48#64 := hsp4.trans hsp3'
  have hAg24 : MemAgreeOn (fun q => Untagged q ∧ P2 q) s2 s4 := fun q ⟨hu, hq⟩ =>
    (hAg34 q ⟨hu, hq⟩).trans (hAg23 q hu)
  have hP2_r0 : ∀ va, InRange rPtr 32 va → P2 va := fun va h =>
    ⟨fun h32 => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 32) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h) h32,
     hPre.rDisjScratch va (hsub0 h)⟩
  have hP2_r64 : ∀ va, InRange (rPtr + 64#64) 32 va → P2 va := fun va h =>
    ⟨fun h32 => range_sub_disj hPre.rLow (off1 := 32) (len1 := 32) (off2 := 64) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va h32 h,
     hPre.rDisjScratch va (hsub64r h)⟩
  have hP2_a64 : ∀ va, InRange (aPtr + 64#64) 32 va → P2 va := fun va h =>
    ⟨fun h32 => by
      rcases hPre.rNoOverlapA with hd | rfl
      · exact hd va (hsub32r h32) (hsub64r h)
      · exact range_sub_disj hPre.rLow (off1 := 32) (len1 := 32) (off2 := 64) (len2 := 32)
          (by omega) (by omega) (Or.inl (by omega)) va h32 h,
     hPre.aDisjScratch va (hsub64r h)⟩
  have hP2_fr : ∀ va, InRange (sp0 - 48#64) 48 va → P2 va := fun va h =>
    ⟨fun h32 => hPre.rDisjFrame va (hsub32r h32) h, hPre.frameDisjScratch va h⟩
  have hRx_4 := feMemAt_of_memAgree_all hRx_2 hAg24 (fun va h => ⟨hUnt_r va (hsub0 h), hP2_r0 va h⟩)
  have hRz_4 := feMemAt_of_memAgree_all hRz_2 hAg24 (fun va h => ⟨hUnt_r va (hsub64r h), hP2_r64 va h⟩)
  have hAz_4 := feMemAt_of_memAgree_all hAz_2 hAg24 (fun va h => ⟨hUnt_a va (hsub64r h), hP2_a64 va h⟩)
  -- Block 2: PC 12 -> 15
  obtain ⟨n2, s5, r2, hAt5, hW5, hsp5, hs5_0, hs5_1, hs5_2, hs5_cs, hAg45⟩ :=
    b2_summary good det hCode s₀ s4 hW4
      (((hs4_cs 19 (by omega) (by omega)).trans (hs3_cs 19 (by omega) (by omega))).trans
        ((hs2_cs 19 (by omega) (by omega)).trans hs1_19))
      (((hs4_cs 20 (by omega) (by omega)).trans (hs3_cs 20 (by omega) (by omega))).trans
        ((hs2_cs 20 (by omega) (by omega)).trans hs1_20))
      (((hs4_cs 21 (by omega) (by omega)).trans (hs3_cs 21 (by omega) (by omega))).trans
        ((hs2_cs 21 (by omega) (by omega)).trans hs1_21)) s4 hAt4 rfl
  have hsp5' : s5.regs.SP_EL0 = sp0 - 48#64 := hsp5.trans hsp4'
  have hRz_5 := feMemAt_of_memAgree_all hRz_4 hAg45 (fun va h => hUnt_r va (hsub64r h))
  have hAz_5 := feMemAt_of_memAgree_all hAz_4 hAg45 (fun va h => hUnt_a va (hsub64r h))
  -- Call 3 (BL 15): ct_fe_cmov(&r->z, &a->z, flag) -> PC 16
  let P3 : BitVec 64 → Prop := fun va => ¬ InRange (rPtr + 64#64) 32 va ∧ ¬ InStackScratch (sp0 - 48#64) feCmovStack va
  have hpc16 : pcAt base 15 + 4#64 = pcAt base 16 := by simp only [pcAt]; bv_omega
  have cC3 := call_fe_cmov good det hBl15 hFeCmov s₀ s5 (rPtr + 64#64) (aPtr + 64#64) flag r.z a.z P3 hW5
    hLowR64 hLowA64 (fun _ h => h.1) (fun va h => by rw [hsp5']; exact h.2)
    (fun sp hW hLR hsp => (hPre.fePreCalls sp hW hLR (hsp.trans hsp5')).2.2)
    hs5_0 hs5_1 hs5_2 hRz_5 hAz_5
  rw [hpc16] at cC3
  obtain ⟨nc3, s6, rc3, hAt6, hW6, hRz_6, hsp6, hs6_cs, hAg56⟩ := cC3 s5 hAt5 rfl
  have hsp6' : s6.regs.SP_EL0 = sp0 - 48#64 := hsp6.trans hsp5'
  have hAg46 : MemAgreeOn (fun q => Untagged q ∧ P3 q) s4 s6 := fun q ⟨hu, hq⟩ =>
    (hAg56 q ⟨hu, hq⟩).trans (hAg45 q hu)
  have hP3_r0 : ∀ va, InRange rPtr 32 va → P3 va := fun va h =>
    ⟨fun h64 => range_sub_disj hPre.rLow (off1 := 0) (len1 := 32) (off2 := 64) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va (by simpa using h) h64,
     hPre.rDisjScratch va (hsub0 h)⟩
  have hP3_r32 : ∀ va, InRange (rPtr + 32#64) 32 va → P3 va := fun va h =>
    ⟨fun h64 => range_sub_disj hPre.rLow (off1 := 32) (len1 := 32) (off2 := 64) (len2 := 32)
       (by omega) (by omega) (Or.inl (by omega)) va h h64,
     hPre.rDisjScratch va (hsub32r h)⟩
  have hP3_fr : ∀ va, InRange (sp0 - 48#64) 48 va → P3 va := fun va h =>
    ⟨fun h64 => hPre.rDisjFrame va (hsub64r h64) h, hPre.frameDisjScratch va h⟩
  have hRx_6 := feMemAt_of_memAgree_all hRx_4 hAg46 (fun va h => ⟨hUnt_r va (hsub0 h), hP3_r0 va h⟩)
  have hRy_6 := feMemAt_of_memAgree_all hRy_4 hAg46 (fun va h => ⟨hUnt_r va (hsub32r h), hP3_r32 va h⟩)
  have hFr6 : Frame48Saved s6 sp0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
    have hAg16_fr : ∀ va, InRange (sp0 - 48#64) 48 va → el0ReadByte? s6 va = el0ReadByte? s1 va := fun va hva => by
      have hu := hUnt_frame va hva
      rw [hAg46 va ⟨hu, hP3_fr va hva⟩, hAg24 va ⟨hu, hP2_fr va hva⟩, hAg12 va ⟨hu, hP1_fr va hva⟩]
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hAg16_fr _ ⟨j, by omega, rfl⟩]; exact hFr1.1 j hj
    · rw [hAg16_fr _ ⟨16 + j, by omega, bv_sub48_add sp0 (show sp0 - 48#64 + 16#64 = sp0 - 32#64 by bv_omega) j⟩]; exact hFr1.2.1 j hj
    · rw [hAg16_fr _ ⟨32 + j, by omega, bv_sub48_add sp0 (show sp0 - 48#64 + 32#64 = sp0 - 16#64 by bv_omega) j⟩]; exact hFr1.2.2 j hj
  -- Block 3 + RET: PC 16 -> retPC
  obtain ⟨n3, t, r3, hAtRet, hspRet, ht19, ht20, ht21, ht29, ht30, ht22, hAg6t⟩ :=
    b3_ret_summary good det hCode hRetCode s₀ s6 hPre hg30 hW6 hsp6' hFr6 s6 hAt6 rfl
  -- Final assembly!
  refine ⟨n0 + nc1 + n1 + nc2 + n2 + nc3 + n3, t,
    (((((r0.append rc1).append r1).append rc2).append r2).append rc3).append r3,
    hAtRet, ?_, ?_, ?_⟩
  · exact gejMemAt_cmov
      (feMemAt_of_memAgree_all hRx_6 hAg6t (fun va h => hUnt_r va (hsub0 h)))
      (feMemAt_of_memAgree_all hRy_6 hAg6t (fun va h => hUnt_r va (hsub32r h)))
      (feMemAt_of_memAgree_all hRz_6 hAg6t (fun va h => hUnt_r va (hsub64r h)))
  · refine ⟨?_, hspRet⟩
    intro i hlo hhi
    by_cases h19 : i = 19; · subst h19; exact ht19
    by_cases h20 : i = 20; · subst h20; exact ht20
    by_cases h21 : i = 21; · subst h21; exact ht21
    by_cases h29 : i = 29; · subst h29; exact ht29
    by_cases h30 : i = 30; · subst h30; exact ht30
    have h22 : 22 ≤ i := by omega
    have h28 : i ≤ 28 := by omega
    exact (ht22 i h22 h28).trans ((hs6_cs i hlo h28).trans ((hs5_cs i hlo h28).trans
      ((hs4_cs i hlo h28).trans ((hs3_cs i hlo h28).trans ((hs2_cs i hlo h28).trans (hs1_22 i h22 h28))))))
  · intro va hP
    have hu := hP_unt va hP
    have hNotR := hP_r va hP
    have hNotStk := hP_stk va hP
    have hNotFr : ¬ InRange (sp0 - 48#64) 48 va := fun h => hNotStk (hPre.stackSplit va h)
    have hNotScr : ¬ InStackScratch (sp0 - 48#64) feCmovStack va := fun h => hNotStk (hPre.scratchSplit va h)
    have hP1 : P1 va := ⟨fun h => hNotR (hsub0 h), hNotScr⟩
    have hP2 : P2 va := ⟨fun h => hNotR (hsub32r h), hNotScr⟩
    have hP3 : P3 va := ⟨fun h => hNotR (hsub64r h), hNotScr⟩
    rw [hAg6t va hu, hAg46 va ⟨hu, hP3⟩, hAg24 va ⟨hu, hP2⟩, hAg12 va ⟨hu, hP1⟩, hAg01 va ⟨hu, hNotFr⟩]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
