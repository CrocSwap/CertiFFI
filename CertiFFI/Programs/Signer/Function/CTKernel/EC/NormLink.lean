/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CmovLink
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Norm
public import CertiFFI.Card.Walk.CalleeFrame

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open Gen.CtFeNorm Gen.CtFeNormWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

structure NormAccess (E : Env) (r : BitVec 64) (s : State) : Prop where
  rd : FE.FeReadAccess s r
  wr : FE.FeWriteAccess E s r
  resume : ∃ w, E.code (gprAt s 30) w

theorem linkedNorm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (code : ∀ i < count, E.code (pcAt base i) (words i)) :
    FeNormCalleeContract E (pcAt base 0) 0 (NormAccess E) := by
  intro s₀ lr dst r P low away _ s atS h
  obtain ⟨rfl,hp,h0,h30,hr⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h30
  have body := FE.ct_fe_norm_contract E good det base code dst r s
  obtain ⟨n,u,run,atU,hb,hmem⟩ := body s atS
    ⟨⟨h0,rfl,fun _ _ _ => rfl,hp.rd,hp.wr,fun _ _ _ => rfl⟩,hr⟩
  obtain ⟨w,hw⟩ := hp.resume
  rw [gprAt_eq_getElem (by decide),h30] at hw
  have site : CalleeFrame.RetSite E (pcAt base (count-1)) lr :=
    ⟨by rw [← show words 26 = CalleeFrame.retX30Word by decide +kernel]; exact code 26 (by decide),⟨w,hw⟩,by have := good.low lr w hw; omega⟩
  obtain ⟨t,ret,atT,post,_⟩ := CalleeFrame.step_ret_at good det site atU
    ((hb.callee 30 (by decide) (by decide)).trans h30)
  refine ⟨n+1,t,run.append ret,atT,?_,⟨?_,post.sp.trans hb.sp⟩,?_⟩
  · refine ⟨FE.feNorm r,?_,FE.feNorm_canonical r,?_⟩
    · exact feMemAt_of_memAgree_all (t := t) (P := fun _ => True) hmem
        (fun q _ => by rw [post.frame q,el0ReadByte_seeReset]) (fun _ _ => trivial)
    · rw [secpP_eq_feP,FE.feNorm_val,Nat.mod_mod]
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_eq_getElem hi,gprAt_eq_getElem hi,post.gpr]
    exact hb.callee i hi hlo
  · intro q hq
    have hbit : q.getLsbD 55 = false := by
      rw [← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_false_iff_not]
      have : q.toNat < 2^55 := low q hq
      omega
    rw [post.frame q,el0ReadByte_seeReset,hb.memFrame q hbit (outsideFoot hp.rd.low (low q hq) (away q hq))]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
