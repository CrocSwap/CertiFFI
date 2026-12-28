/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsHigh
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.SnapshotCall

/-! Run the read-only comparison with an empty write allowance to obtain
the full snapshot memory frame, then widen to the caller's allowance. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V.High
open CertiFFI.Card Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open Gen.CtScIsHighWalk Gen.CtScIsHigh
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Math.Limbs4
open Scalar Scalar.Math
set_option autoImplicit false
set_option maxRecDepth 8192
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {E : Env} {s₀ : State}

private def readOnly (E : Env) : Env := { E with writes := fun _ => False }

private theorem clear (E : Env) (q : BitVec 64) : ¬ TagClosed (readOnly E).writes q := by
  rintro ⟨_,h,_⟩
  exact h

private theorem widen {n : Nat} {s t : State} (r : Run (readOnly E) n s t) :
    Run E n s t := by
  refine ⟨?_,r.walk,r.agree,r.extra,r.vec,fun q lo _ => r.frame q lo (clear E q)⟩
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := r.path main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro st mem
  obtain ⟨miss,region,frame,cur⟩ := each st mem
  exact ⟨miss,region,fun q lo _ => frame q lo (clear E q),cur⟩

structure Post (t : StateSnap) (a : Limbs4) (u : StateSnap) : Prop where
  value : u.g[0] = if a.val > scH then 1#64 else 0#64
  regs : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = t.g[i.val]
  sp : u.sp = t.sp
  mem : u.V = t.V

theorem body (base : BitVec 64) (t : StateSnap) (a : Limbs4)
    (good : E.Safe) (det : CodeDet E.code) (code : Scalar.CodeAt E base listing)
    (lo : ReadOK s₀ t.V t.g[0] 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d0 a.d1))
    (hi : ReadOK s₀ t.V (t.g[0] + 16#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d2 a.d3)) :
    Contract E (pcAt base 0) (pcAt base 27) (atSnap s₀ t) (holds s₀ (Post t a)) := by
  intro s atS hs
  have safe : (readOnly E).Safe :=
    ⟨good.region,good.miss,good.low,fun _ _ _ _ _ => clear E _⟩
  obtain ⟨w,_,cursor⟩ := atS.2
  have bytes : HasLimbs4 s t.g[0] a :=
    ⟨ldpView_of_atState cursor hs lo,ldpView_of_atState cursor hs hi⟩
  have g := hs.2.1
  obtain ⟨n,u,r,atU,_,value,sp,regs⟩ :=
    CtScIsHigh.ct_sc_is_high_contract (readOnly E) safe det base code t.g[0] a t.g t.sp s atS
      ⟨bytes,by rw [g],hs.2.2.1,fun _ _ _ => by rw [g]⟩
  refine ⟨n,u,widen r,atU,⟨u.regs.gpr,t.sp,none,t.V⟩,
    ⟨value,fun i h => regs i.val i.isLt h,rfl,rfl⟩,hs.1.trans r.walk,rfl,sp,trivial,?_⟩
  intro q low
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,r.frame q low.low (clear E q),← IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
  exact hs.2.2.2.2 q low

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V.High
end
