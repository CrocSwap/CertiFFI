/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScNeg
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptScalar

/-! Restrict the write footprint to the two destination pairs at SP+200. -/
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A.Neg
open CertiFFI.Card Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open Gen.CtScNegWalk Gen.CtScNeg
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open CertiFFI.Math.Limbs4 Scalar Scalar.Math
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {E : Env} {s₀ : State} {p : BitVec 64}

private def narrow (E : Env) (p : BitVec 64) : Env :=
  { E with writes := fun q => InFootX p 16 q ∨ InFootX (p + 16#64) 16 q }

private theorem range {q : BitVec 64} (h : TagClosed (narrow E p).writes q) :
    InFoot p 16 q ∨ InFoot (p + 16#64) 16 q := by
  obtain ⟨x,h,e⟩ := h
  rcases h with l | r
  · exact .inl ((inFoot_iff_tagClosed _ _ _).mpr ⟨x,l,e⟩)
  · exact .inr ((inFoot_iff_tagClosed _ _ _).mpr ⟨x,r,e⟩)

private theorem subset (o : CtScInv.Output E s₀ p) {q : BitVec 64}
    (h : TagClosed (narrow E p).writes q) : TagClosed E.writes q :=
  (range h).elim (o.lo.inW q) (o.hi.inW q)

private theorem widen (o : CtScInv.Output E s₀ p) {n : Nat} {s t : State}
    (r : Run (narrow E p) n s t) : Run E n s t := by
  refine ⟨?_,r.walk,r.agree,r.extra,r.vec,fun q lo miss => r.frame q lo (fun h => miss (subset o h))⟩
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := r.path main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro st mem
  obtain ⟨miss,region,frame,cur⟩ := each st mem
  exact ⟨miss,region,fun q lo avoid => frame q lo (fun h => avoid (subset o h)),cur⟩

private theorem permit {s : State} (o : CtScInv.Output E s₀ p)
    (walk : Walk.Walks (seeReset s₀) (seeReset s)) :
    CtScNeg.HalfOutput (narrow E p) s p := by
  refine ⟨o.lo.access.carry walk,o.hi.access.carry walk,fun j hj => walk.normal (o.lo.normal j hj),
    fun j hj => walk.normal (o.hi.normal j hj),o.al,o.ah,?_,?_⟩
  · intro q h
    obtain ⟨x,l,e⟩ := (inFoot_iff_tagClosed _ _ _).mp h
    exact ⟨x,.inl l,e⟩
  · intro q h
    obtain ⟨x,l,e⟩ := (inFoot_iff_tagClosed _ _ _).mp h
    exact ⟨x,.inr l,e⟩

private theorem outside {q : BitVec 64} (low : Untagged q)
    (bound : p.toNat + 16 ≤ 2^55) (far : ¬ (q - p).toNat < 16) : ¬ InFoot p 16 q := by
  intro h
  unfold Untagged at low
  obtain ⟨i,hi,hq⟩ := (inFoot_iff_inFootX (by omega) (by omega)).mp h
  rw [hq,show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega,BitVec.toNat_ofNat] at far
  omega

structure Post (t : StateSnap) (a : Limbs4) (u : StateSnap) : Prop where
  regs : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = t.g[i.val]
  sp : u.sp = t.sp
  mem : u.V = CtScMul.patchLimbs4 t.V t.g[0] (scNeg a)

theorem body (base : BitVec 64) (t : StateSnap) (a : Limbs4) (ha : a.val < scN)
    (good : E.Safe) (det : CodeDet E.code) (code : Scalar.CodeAt E base listing)
    (rd : V.Reads s₀ t.V t.g[1] a) (o : CtScInv.Output E s₀ t.g[0]) :
    Contract E (pcAt base 0) (pcAt base 33) (atSnap s₀ t) (holds s₀ (Post t a)) := by
  intro s atS hs
  have safe : (narrow E t.g[0]).Safe :=
    ⟨good.region,good.miss,good.low,fun p w m j hj h => good.clear p w m j hj (subset o h)⟩
  obtain ⟨w,_,cursor⟩ := atS.2
  have bytes : HasLimbs4 s t.g[1] a :=
    ⟨ldpView_of_atState cursor hs rd.lo,ldpView_of_atState cursor hs rd.hi⟩
  have g := hs.2.1
  have bound : t.g[0].toNat + 32 ≤ 2^55 := by
    have := o.lo.access.low
    have high := o.hi.access.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at high
    omega
  obtain ⟨n,u,r,atU,⟨l,h⟩,sp,regs⟩ :=
    CtScNeg.ct_sc_neg_half _ safe det base code t.g[0] t.g[1] a ha bound t.g t.sp s atS
      ⟨bytes,permit o hs.1,by rw [g],by rw [g],hs.2.2.1,fun _ _ _ => by rw [g]⟩
  refine ⟨n,u,widen o r,atU,⟨u.regs.gpr,t.sp,none,CtScMul.patchLimbs4 t.V t.g[0] (scNeg a)⟩,
    ⟨fun i k => regs i.val i.isLt k,rfl,rfl⟩,hs.1.trans r.walk,rfl,sp,trivial,?_⟩
  intro q low
  simp only [CtScMul.patchLimbs4,Walk.patch]
  split
  · rename_i hi
    have get := h.2.1 _ hi
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show t.g[0] + 16#64 + (q - (t.g[0] + 16#64)) = q by bv_omega] at get
    exact get
  · rename_i hi
    split
    · rename_i lo
      have get := l.2.1 _ lo
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show t.g[0] + (q - (t.g[0])) = q by bv_omega] at get
      exact get
    · rename_i lo
      have miss : ¬ TagClosed (narrow E t.g[0]).writes q :=
        fun m => (range m).elim (outside low o.lo.access.low lo) (outside low o.hi.access.low hi)
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,r.frame q low.low miss,← IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
      exact hs.2.2.2.2 q low

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A.Neg
end

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open CertiFFI.Math.Limbs4 Scalar.Math Gen.CtEcdsaAttemptBlocks
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

structure Negation (E : Env) (base sc : BitVec 64) : Prop where
  code : Scalar.CodeAt E sc Gen.CtScNeg.listing
  link : ∃ imm, Link E (pcAt base 71) (Gen.CtScNegWalk.pcAt sc 0) imm

theorem negateCall {E : Env} {base sc : BitVec 64} {s : State} {t : StateSnap} {a : Limbs4}
    (im : Code E base) (ar : Negation E base sc) (stack : ByteBudget E s t.sp 496)
    (dst : t.g[0] = t.sp + 200#64) (src : t.g[1] = t.sp + 232#64)
    (rd : V.Reads s t.V (t.sp + 232#64) a) (ha : a.val < scN) :
    Contract E (pcAt base 71) (pcAt base 72) (atSnap s t)
      (holds s (V.Written s t 200 (scNeg a))) := by
  let v := linked (pcAt base 71) t
  have x0 : v.g[0] = t.sp + 200#64 := by simp [v,linked,dst]
  have x1 : v.g[1] = t.sp + 232#64 := by simp [v,linked,src]
  have run := Neg.body sc v a ha im.good im.det ar.code
    (by rw [x1]; exact rd) (by rw [x0]; exact scalarOutput stack 25 (by decide))
  obtain ⟨imm,bl⟩ := ar.link
  have entry : E.code (Gen.CtScNegWalk.pcAt sc 0) (Gen.CtScNeg.words 0) := ar.code 0 (by decide)
  have ret : E.code (Gen.CtScNegWalk.pcAt sc 33) (Gen.CtScNeg.words 33) := ar.code 33 (by decide)
  rw [show Gen.CtScNeg.words 33 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  obtain ⟨w,resume⟩ := im.code.2 72 (by decide)
  have low := im.low 72 (by decide)
  rw [nextPC base 71] at resume low ⊢
  refine through (P := Neg.Post v a) im.good im.det bl entry
    (by have := im.good.low _ _ entry; omega) ret resume low
    (Contract.conseq (fun _ h => h) run ?_) ?_ ?_
  · rintro z ⟨u,h,hu⟩
    exact ⟨u,⟨h.regs 30 (by decide),h⟩,hu⟩
  · intro u h
    refine V.writeResult (t := t) (u := u) ⟨h.sp,?_⟩ stack 0 200 (by decide) (by decide)
      (scNeg a) t.V (fun _ _ => rfl) ?_
    · intro j lo hi
      simpa (disch := omega) [v,linked] using h.regs j lo
    · rw [h.mem,x0]; rfl
  · exact fun _ h => ⟨h.regs,h.sp,h.mem⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
