/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaAttemptBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaVerifyKeyBlocks

/-! The two bodies reserve 496 bytes at entry, leaving 3312 bytes
for nested calls in the inner loop's 3808-byte budget. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable {E : Env} {s : State} {sp : BitVec 64}

theorem bodyStack (h : StackBudget E s (sp - 3808#64) 3808) :
    StackBudget E s (sp - 496#64) 496 ∧ StackBudget E s (sp - 496#64 - 3312#64) 3312 := by
  have own := h.sub 207 496 (by decide)
  have nested := h.sub 0 3312 (by decide)
  rw [show sp - 3808#64 + BitVec.ofNat 64 (16 * 207) = sp - 496#64 by bv_omega] at own
  rw [show sp - 496#64 - 3312#64 = sp - 3808#64 by bv_omega]
  exact ⟨own, by simpa using nested⟩

open Gen.CtEcdsaAttemptBlocks in
theorem attemptPrologue (h : StackBudget E s (sp - 3808#64) 3808)
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (fl : Option (BitVec 4)) (V : Bytes) :
    Block0Ok E s base g sp fl V := by
  have own := (bodyStack h).1
  have eq : b0_sp_1 base g sp fl V = sp - 496#64 := by
    unfold b0_sp_1
    rw [EC.subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  have aligned : stackOK (b0_sp_1 base g sp fl V) 31#5 := by
    rw [eq]
    intro _
    simpa using own.alignBits 0 (by decide)
  constructor
  · rw [eq]
    exact own.writeNormal16 (k := 25) (by decide)
  · rw [eq]
    exact own.align8_at 50
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 30) (by decide)
  · rw [eq]
    exact own.align8_at 60
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 26) (by decide)
  · rw [eq]
    exact own.align8_at 52
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 27) (by decide)
  · rw [eq]
    exact own.align8_at 54
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 28) (by decide)
  · rw [eq]
    exact own.align8_at 56
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 29) (by decide)
  · rw [eq]
    exact own.align8_at 58
  · exact aligned

open Gen.CtEcdsaVerifyKeyBlocks in
theorem verifyKeyPrologue (h : StackBudget E s (sp - 3808#64) 3808)
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (fl : Option (BitVec 4)) (V : Bytes) :
    Block0Ok E s base g sp fl V := by
  have own := (bodyStack h).1
  have eq : b0_sp_1 base g sp fl V = sp - 496#64 := by
    unfold b0_sp_1
    rw [EC.subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  have aligned : stackOK (b0_sp_1 base g sp fl V) 31#5 := by
    rw [eq]
    intro _
    simpa using own.alignBits 0 (by decide)
  constructor
  · rw [eq]
    exact own.writeNormal16 (k := 27) (by decide)
  · rw [eq]
    exact own.align8_at 54
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 30) (by decide)
  · rw [eq]
    exact own.align8_at 60
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 28) (by decide)
  · rw [eq]
    exact own.align8_at 56
  · exact aligned
  · rw [eq]
    exact own.writeNormal16 (k := 29) (by decide)
  · rw [eq]
    exact own.align8_at 58
  · exact aligned

open EC

open Gen.CtEcdsaAttemptBlocks in
theorem attemptEntry (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (code : CodeAt E base) (v : StateSnap)
    (h : StackBudget E s (v.sp - 3808#64) 3808) :
    let u := block0_out base v.g v.sp v.fl v.V
    Contract E (pcAt base 0) (pcAt base 12) (atSnap s v) (atSnap s u) ∧
    u.sp = v.sp - 496#64 ∧ u.g[0] = u.sp + 360#64 ∧ u.g[1] = v.g[1] := by
  refine ⟨block0 E good det s base v.g v.sp v.fl v.V code (attemptPrologue h _ _ _ _), ?_, ?_, ?_⟩
  · change b0_sp_1 base v.g v.sp v.fl v.V = _
    unfold b0_sp_1
    rw [subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  · dsimp only [block0_out]
    unfold b0_g_12 b0_g_8 b0_g_6 b0_g_5 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq' _ (by decide) (by decide), subImm_gpr_val (pcAt base 5) _ _ 0 29 40 (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq' _ (by decide) (by decide), addImm_sp_val (pcAt base 2) _ _ 29 400]
    change b0_sp_1 base v.g v.sp v.fl v.V + 400#64 - 40#64 = _
    bv_omega
  · dsimp only [block0_out]
    unfold b0_g_12 b0_g_8 b0_g_6 b0_g_5 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]

open Gen.CtEcdsaVerifyKeyBlocks in
theorem verifyKeyEntry (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (code : CodeAt E base) (v : StateSnap)
    (h : StackBudget E s (v.sp - 3808#64) 3808) :
    let u := block0_out base v.g v.sp v.fl v.V
    Contract E (pcAt base 0) (pcAt base 10) (atSnap s v) (atSnap s u) ∧
    u.sp = v.sp - 496#64 ∧ u.g[0] = u.sp + 400#64 ∧ u.g[1] = v.g[0] := by
  refine ⟨block0 E good det s base v.g v.sp v.fl v.V code (verifyKeyPrologue h _ _ _ _), ?_, ?_, ?_⟩
  · change b0_sp_1 base v.g v.sp v.fl v.V = _
    unfold b0_sp_1
    rw [subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  · dsimp only [block0_out]
    unfold b0_g_9 b0_g_7 b0_g_6 b0_g_5 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq' _ (by decide) (by decide), subImm_gpr_val (pcAt base 6) _ _ 0 29 32 (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq' _ (by decide) (by decide), addImm_sp_val (pcAt base 2) _ _ 29 432]
    change b0_sp_1 base v.g v.sp v.fl v.V + 432#64 - 32#64 = _
    bv_omega
  · dsimp only [block0_out]
    unfold b0_g_9 b0_g_7 b0_g_6 b0_g_5 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val _ 0 1 (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rfl

open Gen.CtEcdsaAttemptBlocks in
theorem attemptEntryFrame (base : BitVec 64) (v : StateSnap) (q : BitVec 64)
    (away : ¬ InRange (v.sp - 496#64) 496 q) :
    (block0_out base v.g v.sp v.fl v.V).V q = v.V q := by
  have eq : b0_sp_1 base v.g v.sp v.fl v.V = v.sp - 496#64 := by
    unfold b0_sp_1
    rw [subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  have sep (k : Nat) (fit : k + 16 ≤ 496) :
      ¬ InRange (b0_sp_1 base v.g v.sp v.fl v.V + BitVec.ofNat 64 k) 16 q := by
    rw [eq]
    exact fun h => away (inRange_sub fit h)
  dsimp only [block0_out]
  unfold b0_V_11
  erw [patch_outside (sep 464 (by decide))]
  unfold b0_V_10
  erw [patch_outside (sep 448 (by decide))]
  unfold b0_V_9
  erw [patch_outside (sep 432 (by decide))]
  unfold b0_V_7
  erw [patch_outside (sep 416 (by decide))]
  unfold b0_V_4
  erw [patch_outside (sep 480 (by decide))]
  unfold b0_V_2
  erw [patch_outside (sep 400 (by decide))]

open Gen.CtEcdsaVerifyKeyBlocks in
theorem verifyKeyEntryFrame (base : BitVec 64) (v : StateSnap) (q : BitVec 64)
    (away : ¬ InRange (v.sp - 496#64) 496 q) :
    (block0_out base v.g v.sp v.fl v.V).V q = v.V q := by
  have eq : b0_sp_1 base v.g v.sp v.fl v.V = v.sp - 496#64 := by
    unfold b0_sp_1
    rw [subImm_sp_val (pcAt base 0) _ _ 31 496]
    rfl
  have sep (k : Nat) (fit : k + 16 ≤ 496) :
      ¬ InRange (b0_sp_1 base v.g v.sp v.fl v.V + BitVec.ofNat 64 k) 16 q := by
    rw [eq]
    exact fun h => away (inRange_sub fit h)
  dsimp only [block0_out]
  unfold b0_V_10
  erw [patch_outside (sep 464 (by decide))]
  unfold b0_V_8
  erw [patch_outside (sep 448 (by decide))]
  unfold b0_V_4
  erw [patch_outside (sep 480 (by decide))]
  unfold b0_V_2
  erw [patch_outside (sep 432 (by decide))]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
