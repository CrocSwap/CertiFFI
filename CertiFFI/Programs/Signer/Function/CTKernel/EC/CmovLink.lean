/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Card.Walk.CalleeFrame

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot TagEq untag)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open Gen.CtFeCmov Gen.CtFeCmovWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

structure CmovAccess (E : Env) (r a : BitVec 64) (s : State) : Prop where
  rd : FE.FeReadAccess s r
  src : FE.FeReadAccess s a
  wr : FE.FeWrite8Access E s r
  aliasOK : r = a ∨ FE.Disjoint32 r a
  resume : ∃ w, E.code (gprAt s 30) w

private theorem lowUntag {p : BitVec 64} (h : p.toNat < 2^55) : untag p = p := by
  unfold untag
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem outsideFoot {p q : BitVec 64} {n : Nat} (hp : p.toNat + n ≤ 2^55)
    (hq : q.toNat < 2^55) (out : ¬ InRange p n q) : ¬ InFoot p n q := by
  rintro ⟨j,hj,eq⟩
  unfold TagEq at eq
  rw [lowUntag hq, lowUntag (untagged_of_inRange hp ⟨j,hj,rfl⟩)] at eq
  exact out ⟨j,hj,eq⟩

theorem linkedCmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    (base : BitVec 64) (code : ∀ i < count, E.code (pcAt base i) (words i)) :
    FeCmovCalleeContract E (pcAt base 0) 0 (CmovAccess E) := by
  intro s₀ lr dst src flag r a P low away _ s atS h
  obtain ⟨rfl,hp,h0,h1,h2,h30,hr,ha⟩ := h
  rw [gprAt_eq_getElem (by decide)] at h0 h1 h2 h30
  have body := FE.ct_fe_cmov_contract E good det base code dst src flag r a s hp.aliasOK
  obtain ⟨n,u,run,atU,hb,hmem⟩ := body s atS
    ⟨⟨h0,h1,rfl,fun _ _ _ => rfl,hp.rd,hp.src,hp.wr,fun _ _ _ => rfl⟩,h2,hr,ha⟩
  obtain ⟨w,hw⟩ := hp.resume
  rw [gprAt_eq_getElem (by decide),h30] at hw
  have site : CalleeFrame.RetSite E (pcAt base (count-1)) lr :=
    ⟨by rw [← show words 25 = CalleeFrame.retX30Word by decide +kernel]; exact code 25 (by decide),⟨w,hw⟩,by have := good.low lr w hw; omega⟩
  obtain ⟨t,ret,atT,post,_⟩ := CalleeFrame.step_ret_at good det site atU
    ((hb.callee 30 (by decide) (by decide)).trans h30)
  refine ⟨n+1,t,run.append ret,atT,?_,⟨?_,post.sp.trans hb.sp⟩,?_⟩
  · have bit : flag &&& 1#64 = 0#64 ∨ flag &&& 1#64 = 1#64 := by
      have bound : (flag &&& 1#64).toNat < 2 := by
        rw [BitVec.toNat_and, show (1#64).toNat = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rcases (show (flag &&& 1#64).toNat = 0 ∨ (flag &&& 1#64).toNat = 1 by omega) with h|h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    have out := feMemAt_of_memAgree_all (t := t) (P := fun _ => True) hmem
      (fun q _ => by rw [post.frame q,el0ReadByte_seeReset]) (fun _ _ => trivial)
    rcases bit with h|h <;> simpa [feCmovVal,h] using out
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_eq_getElem hi,gprAt_eq_getElem hi,post.gpr]
    exact hb.callee i hi hlo
  · intro q hq
    have hbit : q.getLsbD 55 = false := by
      rw [← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_false_iff_not]
      have := low q hq
      omega
    rw [post.frame q,el0ReadByte_seeReset,hb.memFrame q hbit (outsideFoot hp.rd.low (low q hq) (away q hq))]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
