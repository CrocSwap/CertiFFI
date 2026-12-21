/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BinaryLink

/-! Discharge the eight EC field interfaces using FE.Link and the
mapped continuation supplied by each concrete BL. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
open Gen Secp256k1Table CertiFFI.Math.Limbs4
set_option autoImplicit false
set_option maxHeartbeats 600000

def fieldPCs (b : BitVec 64) : FeAddrs where
  cmov := CtFeCmovWalk.pcAt b 0
  isZero := CtFeIsZeroWalk.pcAt b 0
  add := CtFeAddBlocks.pcAt b 0
  sub := CtFeSubBlocks.pcAt b 0
  mul := CtFeMulBlocks.pcAt b 0
  sqr := CtFeSqrWalk.pcAt b 0
  inv := CtFeInvWalk.pcAt b 0
  norm := CtFeNormWalk.pcAt b 0

structure FieldImage (E : Env) (b : BitVec 64) : Prop where
  norm : ∀ i < CtFeNorm.count, E.code (CtFeNormWalk.pcAt b i) (CtFeNorm.words i)
  cmov : ∀ i < CtFeCmov.count, E.code (CtFeCmovWalk.pcAt b i) (CtFeCmov.words i)
  zero : ∀ i < CtFeIsZero.count, i ≠ 8 → E.code (CtFeIsZeroWalk.pcAt b i) (CtFeIsZero.words i)
  add : CtFeAddBlocks.CodeAt E b ∧ E.code (CtFeAddBlocks.pcAt b (CtFeAdd.count - 1)) CalleeFrame.retX30Word
  sub : CtFeSubBlocks.CodeAt E b ∧ E.code (CtFeSubBlocks.pcAt b (CtFeSub.count - 1)) CalleeFrame.retX30Word
  mul : CtFeMulBlocks.CodeAt E b ∧ E.code (CtFeMulBlocks.pcAt b (CtFeMul.count - 1)) CalleeFrame.retX30Word
  sqr : ∀ i < CtFeSqr.count, i ≠ 3 → E.code (CtFeSqrWalk.pcAt b i) (CtFeSqr.words i)
  sqrN : ∀ i < CtFeSqrN.count, i ≠ 13 → E.code (CtFeSqrNRegion.pcAt b i) (CtFeSqrN.words i)
  sqrNLow : (b + CtFeSqrN.entry).toNat + 4 * CtFeSqrN.count ≤ 2^55
  inv : FE.InvLinks E b (CtFeSqrWalk.pcAt b 0) (CtFeSqrNRegion.pcAt b 0) (CtFeMulBlocks.pcAt b 0)
  blAdd : ∃ w i, CalleeFrame.BlSite E (CtFeAddBlocks.pcAt b 21) (CtFeNormWalk.pcAt b 0) w i
  blSub : ∃ w i, CalleeFrame.BlSite E (CtFeSubBlocks.pcAt b 37) (CtFeNormWalk.pcAt b 0) w i
  blMul : ∃ w i, CalleeFrame.BlSite E (CtFeMulBlocks.pcAt b 126) (CtFeNormWalk.pcAt b 0) w i
  blZero : ∃ w i, CalleeFrame.BlSite E (CtFeIsZeroWalk.pcAt b 8) (CtFeNormWalk.pcAt b 0) w i
  blSqr : ∃ w i, CalleeFrame.BlSite E (CtFeSqrWalk.pcAt b 3) (CtFeMulBlocks.pcAt b 0) w i
  blSqrN : ∃ w i, CalleeFrame.BlSite E (CtFeSqrNRegion.pcAt b 13) (CtFeSqrWalk.pcAt b 0) w i

variable {E : Env} {b : BitVec 64}

private theorem mappedLow (good : E.Safe) {pc : BitVec 64} {w : BitVec 32}
    (hw : E.code pc w) : pc.toNat < 2^55 := by have := good.low pc w hw; omega

theorem FieldImage.linkZero (im : FieldImage E b) (good : E.Safe) (det : CodeDet E.code) :
    FeIsZeroCalleeContract E (fieldPCs b).isZero 48 (fieldPres E).isZero := by
  intro s₀ lr x a P low stack s atS h
  obtain ⟨rfl,⟨c,src⟩,h0,h30,ha⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h30
  have resume := c.ret good h30
  obtain ⟨w,i,site⟩ := im.blZero
  have body := FE.ct_fe_is_zero_linked E good det b b lr x (s.regs.SP_EL0 - 48#64) a w i s h30
    im.zero im.norm site (mappedLow good (im.zero 9 (by decide) (by decide))) resume.1 resume.2 (c.input src)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨h0,by rw [BitVec.sub_add_cancel],fun _ _ _ => rfl,src.read,c.stack,ha,fun _ _ => rfl⟩
  obtain ⟨out,sp,cs,_,mem⟩ := post
  refine ⟨n,t,run,atT,?_,⟨?_,by simpa only [BitVec.sub_add_cancel] using sp⟩,?_⟩
  · rw [gprAt_eq_getElem (by decide),out,FE.feIsZero_spec,secpP_eq_feP]
    simp only [beq_iff_eq]
  · intro j hlo hhi
    have hj : j < 31 := by omega
    rw [gprAt_eq_getElem hj,gprAt_eq_getElem hj]
    exact cs j hj hlo
  · intro q hq
    apply mem q _ (outsideFoot c.stack.low (low q hq) (stack q hq))
    have : q.toNat < 2^55 := low q hq
    rw [← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega

theorem FieldImage.linkSqr (im : FieldImage E b) (good : E.Safe) (det : CodeDet E.code) :
    FeSqrCalleeContract E (fieldPCs b).sqr 80 (fieldPres E).sqr := by
  intro s₀ lr r x a P low away stack s atS h
  obtain ⟨rfl,⟨c,dst,src⟩,h0,h1,h30,ha⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h30
  have resume := c.ret good h30
  obtain ⟨w,i,site⟩ := im.blSqr
  obtain ⟨wm,j,msite⟩ := im.blMul
  obtain ⟨_,hw⟩ := im.mul.1.2 127 (by decide)
  have eq : s.regs.SP_EL0 - 16#64 - 64#64 = s.regs.SP_EL0 - 80#64 := by bv_omega
  have body := FE.ct_fe_sqr_linked E good det b b b lr r x (s.regs.SP_EL0 - 16#64) a w i wm j s h30
    im.sqr im.mul im.norm site msite (mappedLow good (im.sqr 4 (by decide) (by decide)))
    (mappedLow good hw) resume.1 resume.2 (by rw [eq]; exact c.input src) (by rw [eq]; exact c.output dst)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨h0,h1,by rw [BitVec.sub_add_cancel],fun _ _ _ => rfl,by rw [eq]; exact c.stack,
      src.read,dst.read,dst.write,ha,fun _ _ => rfl⟩
  obtain ⟨sp,cs,_,_,_,out,mem⟩ := post
  refine ⟨n,t,run,atT,⟨_,out,FE.feSqr_canonical a,?_⟩,⟨?_,by simpa only [BitVec.sub_add_cancel] using sp⟩,?_⟩
  · rw [secpP_eq_feP,FE.feSqr_val,Nat.mod_mod]
  · intro k hlo hhi
    have hk : k < 31 := by omega
    rw [gprAt_eq_getElem hk,gprAt_eq_getElem hk]
    exact cs k hk hlo
  · intro q hq
    rw [eq] at mem
    exact mem q (low q hq) (outsideFoot dst.read.low (low q hq) (away q hq))
      (outsideFoot c.stack.low (low q hq) (stack q hq))

def FermatP : Prop := ∀ x : Nat, x % FE.feP ≠ 0 → x ^ (FE.feP - 1) % FE.feP = 1

private theorem inverseValue (fermat : FermatP) (a : Limbs4) :
    (a.val % secpP = 0 → (FE.feInvLimbs a).val % secpP = 0) ∧
    (a.val % secpP ≠ 0 → (a.val * (FE.feInvLimbs a).val) % secpP = 1) := by
  rw [secpP_eq_feP, FE.feInvLimbs_val, Nat.mod_mod, Nat.mul_mod_mod]
  have step : FE.feP - 1 = (FE.feP - 2).succ := by decide
  constructor
  · intro h
    rw [Nat.pow_mod, h, Nat.zero_pow (by decide : 0 < FE.feP - 2), Nat.zero_mod]
  · intro h
    rw [Nat.mul_comm, ← Nat.pow_succ, ← step]
    exact fermat _ h

theorem FieldImage.linkInv (im : FieldImage E b) (good : E.Safe) (det : CodeDet E.code)
    (fermat : FermatP) :
    FeInvCalleeContract E (fieldPCs b).inv 368 (fieldPres E).inv := by
  intro s₀ lr r x a P low away stack s atS h
  obtain ⟨rfl,⟨c,dst,src⟩,h0,h1,h30,ha⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h30
  have resume := c.ret good h30
  obtain ⟨wn,k,nsite⟩ := im.blSqrN
  obtain ⟨w,i,site⟩ := im.blSqr
  obtain ⟨wm,j,msite⟩ := im.blMul
  obtain ⟨_,hw⟩ := im.mul.1.2 127 (by decide)
  have eq : s.regs.SP_EL0 - 224#64 - 144#64 = s.regs.SP_EL0 - 368#64 := by bv_omega
  have body := FE.ct_fe_inv_linked E good det b b b b b lr r x (s.regs.SP_EL0 - 224#64) a
    wn k w i wm j s h30 im.inv im.sqrN im.sqr im.mul im.norm nsite site msite im.sqrNLow
    (mappedLow good (im.sqrN 14 (by decide) (by decide))) (mappedLow good (im.sqr 4 (by decide) (by decide)))
    (mappedLow good hw) resume.1 resume.2 src.read.low dst.read.low
    (by rw [eq]; exact c.input src) (by rw [eq]; exact c.output dst)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨h0,h1,by rw [BitVec.sub_add_cancel],fun _ _ _ => rfl,⟨by rw [eq]; exact c.stack,
      src.read,dst.read,dst.write⟩,ha,fun _ _ => rfl⟩
  obtain ⟨sp,cs,_,out,mem⟩ := post
  refine ⟨n,t,run,atT,⟨_,out,FE.feInvLimbs_canonical a,inverseValue fermat a⟩,
    ⟨?_,by simpa only [BitVec.sub_add_cancel] using sp⟩,?_⟩
  · intro k hlo hhi
    have hk : k < 31 := by omega
    rw [gprAt_eq_getElem hk,gprAt_eq_getElem hk]
    exact cs k hk hlo
  · intro q hq
    rw [eq] at mem
    exact mem q (low q hq) (outsideFoot dst.read.low (low q hq) (away q hq))
      (outsideFoot c.stack.low (low q hq) (stack q hq))

theorem FieldImage.callees (im : FieldImage E b) (good : E.Safe) (det : CodeDet E.code)
    (fermat : FermatP) : FeCallees E (fieldPCs b) fieldDepths (fieldPres E) := by
  obtain ⟨wa,ia,sa⟩ := im.blAdd
  obtain ⟨ws,is,ss⟩ := im.blSub
  obtain ⟨wm,im',sm⟩ := im.blMul
  exact ⟨linkedCmov good det b im.cmov,im.linkZero good det,
    linkedAdd good det b wa ia im.add im.norm sa,linkedSub good det b ws is im.sub im.norm ss,
    linkedMul good det b wm im' im.mul im.norm sm,im.linkSqr good det,im.linkInv good det fermat,
    linkedNorm good det b im.norm⟩

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
