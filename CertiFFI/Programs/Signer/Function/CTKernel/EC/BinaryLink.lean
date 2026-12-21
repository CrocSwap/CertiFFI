/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.FieldAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Link

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false

variable {E : Env} {s : State} {d : Nat} {lr : BitVec 64}

theorem FieldCall.ret (c : FieldCall E d s) (good : E.Safe) (link : s.regs.gpr[30] = lr) :
    (∃ w, E.code lr w) ∧ lr.toNat < 2^55 := by
  obtain ⟨w,hw⟩ := c.resume
  rw [gprAt_eq_getElem (by decide),link] at hw
  exact ⟨⟨w,hw⟩,by have := good.low lr w hw; omega⟩

theorem linkedAdd (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (w : BitVec 32) (imm : BitVec 26)
    (code : Gen.CtFeAddBlocks.CodeAt E base ∧
      E.code (Gen.CtFeAddBlocks.pcAt base (Gen.CtFeAdd.count - 1)) CalleeFrame.retX30Word)
    (norm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt base i) (Gen.CtFeNorm.words i))
    (site : CalleeFrame.BlSite E (Gen.CtFeAddBlocks.pcAt base 21) (Gen.CtFeNormWalk.pcAt base 0) w imm) :
    FeAddCalleeContract E (Gen.CtFeAddBlocks.pcAt base 0) 16 (fieldBinary E 16) := by
  intro s₀ lr r x y a b P ca cb low away stack s atS h
  obtain ⟨rfl,⟨c,dst,ra,rb⟩,h0,h1,h2,h30,ha,hb⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h2 h30
  have resume := c.ret good h30
  obtain ⟨word,hw⟩ := code.1.2 22 (by decide)
  have next := good.low _ word hw
  have body := FE.ct_fe_add_linked E good det base base lr r x y
    (s.regs.SP_EL0 - 16#64) a b w imm s h30 code norm site (by omega)
    resume.1 resume.2 (c.output dst)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨rfl,h0,h1,h2,by rw [BitVec.sub_add_cancel],c.stack,ra.read,rb.read,dst.read,dst.write,ha,hb,
      c.input ra,c.input rb,c.output dst⟩
  refine ⟨n,t,run,atT,⟨_,post.res,FE.feAdd_canonical a b,?_⟩,
    ⟨?_,by simpa only [BitVec.sub_add_cancel] using post.sp⟩,?_⟩
  · rw [secpP_eq_feP,FE.feAdd_val ca cb,Nat.mod_mod]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_eq_getElem hi,gprAt_eq_getElem hi]
    exact post.callee i hi hlo
  · intro q hq
    exact post.memFrame q (low q hq) (outsideFoot dst.read.low (low q hq) (away q hq))
      (outsideFoot c.stack.low (low q hq) (stack q hq))

theorem linkedSub (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (w : BitVec 32) (imm : BitVec 26)
    (code : Gen.CtFeSubBlocks.CodeAt E base ∧
      E.code (Gen.CtFeSubBlocks.pcAt base (Gen.CtFeSub.count - 1)) CalleeFrame.retX30Word)
    (norm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt base i) (Gen.CtFeNorm.words i))
    (site : CalleeFrame.BlSite E (Gen.CtFeSubBlocks.pcAt base 37) (Gen.CtFeNormWalk.pcAt base 0) w imm) :
    FeSubCalleeContract E (Gen.CtFeSubBlocks.pcAt base 0) 16 (fieldBinary E 16) := by
  intro s₀ lr r x y a b P ca cb low away stack s atS h
  obtain ⟨rfl,⟨c,dst,ra,rb⟩,h0,h1,h2,h30,ha,hb⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h2 h30
  have resume := c.ret good h30
  obtain ⟨word,hw⟩ := code.1.2 38 (by decide)
  have next := good.low _ word hw
  have body := FE.ct_fe_sub_linked E good det base base lr r x y
    (s.regs.SP_EL0 - 16#64) a b w imm s h30 code norm site (by omega)
    resume.1 resume.2 (c.output dst)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨rfl,h0,h1,h2,by rw [BitVec.sub_add_cancel],ha,hb,ca,cb,ra.read,rb.read,dst.read,dst.write,c.stack,
      c.input ra,c.input rb,c.output dst⟩
  refine ⟨n,t,run,atT,⟨_,post.res,FE.feSub_canonical a b,?_⟩,
    ⟨?_,by simpa only [BitVec.sub_add_cancel] using post.sp⟩,?_⟩
  · have bound : b.val < FE.feP := cb
    rw [secpP_eq_feP,FE.feSub_val ca cb,Nat.mod_add_mod,
      Nat.sub_add_cancel (by omega),Nat.add_mod_right]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_eq_getElem hi,gprAt_eq_getElem hi]
    exact post.callee i hi hlo
  · intro q hq
    exact post.memFrame q (low q hq) (outsideFoot dst.read.low (low q hq) (away q hq))
      (outsideFoot c.stack.low (low q hq) (stack q hq))

theorem linkedMul (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (w : BitVec 32) (imm : BitVec 26)
    (code : Gen.CtFeMulBlocks.CodeAt E base ∧
      E.code (Gen.CtFeMulBlocks.pcAt base (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (norm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt base i) (Gen.CtFeNorm.words i))
    (site : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt base 126) (Gen.CtFeNormWalk.pcAt base 0) w imm) :
    FeMulCalleeContract E (Gen.CtFeMulBlocks.pcAt base 0) 64 (fieldBinary E 64) := by
  intro s₀ lr r x y a b P low away stack s atS h
  obtain ⟨rfl,⟨c,dst,ra,rb⟩,h0,h1,h2,h30,ha,hb⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h2 h30
  have resume := c.ret good h30
  obtain ⟨word,hw⟩ := code.1.2 127 (by decide)
  have next := good.low _ word hw
  have body := FE.ct_fe_mul_linked E good det base base lr r x y
    (s.regs.SP_EL0 - 64#64) a b w imm s h30 code norm site (by omega)
    resume.1 resume.2 (c.output dst)
  obtain ⟨n,t,run,atT,post⟩ := body s atS
    ⟨rfl,h0,h1,h2,by rw [BitVec.sub_add_cancel],c.stack,ra.read,rb.read,dst.read,dst.write,ha,hb,
      c.input ra,c.input rb,c.output dst⟩
  refine ⟨n,t,run,atT,⟨_,post.res,FE.feMul_canonical a b,?_⟩,
    ⟨?_,by simpa only [BitVec.sub_add_cancel] using post.sp⟩,?_⟩
  · rw [secpP_eq_feP,FE.feMul_val,Nat.mod_mod]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_eq_getElem hi,gprAt_eq_getElem hi]
    exact post.callee i hi hlo
  · intro q hq
    exact post.memFrame q (low q hq) (outsideFoot dst.read.low (low q hq) (away q hq))
      (outsideFoot c.stack.low (low q hq) (stack q hq))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
