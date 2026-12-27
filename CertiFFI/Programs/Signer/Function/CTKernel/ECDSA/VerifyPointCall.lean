/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPoints

/-! Rebuild each point call from the live stack and its actual branch target. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

open EC CertiFFI.Math.WeierstrassJac FE
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitMem
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000

open EC.Secp256k1Table

structure Curve (α : Type) [FieldLaw Fp] where
  law : AddMonoidLaw α
  embed : α → AffPt Fp
  zero : embed law.zero = .inf
  add : ∀ x y, embed (law.add x y) = affAdd (embed x) (embed y)
  G : α
  generator : embed G = (ctGTableGeVal 1).toAffPt

structure Points (E : Env) (base b fe : BitVec 64) [fl : FieldLaw Fp] where
  image : PointImage E b fe
  compat : FpCompat fl
  fermat : FermatP
  gen : ∀ i : Nat, i = 44 ∨ i = 61 →
    ∃ imm, Link E (pcAt base i) (Gen.CtEcmultGenBlocks.pcAt b 0) imm
  affine : ∀ i : Nat, i = 47 ∨ i = 72 →
    ∃ imm, Link E (pcAt base i) (Gen.CtGejToAffineBlocks.pcAt b 0) imm
  mult : ∃ imm, Link E (pcAt base 65) (Gen.CtEcmultBlocks.pcAt b 0) imm
  add : ∃ imm, Link E (pcAt base 69) (Gen.CtGejAddBlocks.pcAt b 0) imm

structure TableView (s : State) (v : StateSnap) (p : BitVec 64) : Prop where
  data : TableData s p
  sep : ∀ q, InRange p (15*72) q → beyond v.sp q
  bytes : ∀ q, InRange p (15*72) q → v.V q = el0ReadByte? s q

variable {E : Env} {base b fe p : BitVec 64} {s z : State} {v t : StateSnap}

theorem TableView.actual (h : TableView s v p) (live : Live s v t)
    (st : atSnap s t z) : TableData z p := by
  have r := h.data
  refine ⟨r.low,?_,fun k hk => (r.read k hk).carry st.1,r.align,
    fun k hk j hj => st.1.normal (r.normal k hk j hj)⟩
  intro k hk
  have agree : MemAgreeOn (InRange p (15*72)) s z := by
    intro q inside
    rw [el0ReadByte_of_atState st (untagged_of_inRange r.low inside),
      live.frame q (h.sep q inside),h.bytes q inside]
  have eq : ∀ q, InRange (p + BitVec.ofNat 64 (72*k)) 72 q → InRange p (15*72) q :=
    fun _ hq => inRange_sub (off := 72*k) (by omega) hq
  have g := r.mem k hk
  exact ⟨feMemAt_of_memAgree_all g.1 agree (fun _ hq => eq _ (inRange_sub
      (off := 0) (len := 32) (by decide) (by simpa using hq))),
    feMemAt_of_memAgree_all g.2.1 agree (fun _ hq => eq _ (inRange_sub (off := 32) (by decide) hq)),
    word64At_of_memAgree_all g.2.2 agree (fun _ hq => eq _ (inRange_sub (off := 64) (by decide) hq))⟩

theorem TableView.away (h : TableView s v p) (live : Live s v t) :
    DisjointRange p (15*72) (t.sp - 1200#64) 1200 := by
  intro q inside
  have far := h.sep q inside
  rw [show v.sp = t.sp + 496#64 by rw [live.sp]; bv_omega] at far
  have lo := nestedOutside far 1200 (by decide)
  rintro ⟨i,hi,rfl⟩
  bv_omega

theorem affineOutput (stack : ByteBudget E s p 496) : AffineOutput E s (p + 40#64) := by
  refine ⟨(pointSlot (k := 5) stack (by decide : 8*5+72 ≤ 496)).1,?_,?_,?_⟩
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 40 + 32 * i = 8*(5+4 * i) by omega]
    exact (fieldSlot stack _ (by omega)).2.toFeWriteAccess
  · rw [BitVec.add_assoc]; exact (stack.write 104 8 (by decide)).1
  · rw [BitVec.add_assoc]; exact stack.align8_at 13

theorem unlinked {pc : BitVec 64} {k n : Nat} {w : StateSnap}
    (h : Effect (linked pc t) k n w) : Effect t k n w := by
  refine ⟨⟨h.sp,?_⟩,h.locals,h.outside⟩
  intro i lo hi
  simpa (disch := omega) [linked] using h.regs i lo hi

theorem Live.link (h : Live s v t) (pc : BitVec 64) : Live s v (linked pc t) := by
  apply h.step (u := linked pc t) rfl
  · intro i lo hi; simp (disch := omega) [linked]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem pointCall {i k n depth : Nat} {target : BitVec 64} {R : State → Prop}
    {Q : StateSnap → Prop} (im : Code E base) (_small : i+1 < Gen.CtEcdsaVerifyKey.count)
    (link : ∃ imm, Link E (pcAt base i) target imm) (entry : ∃ w, E.code target w)
    (fit : k+n ≤ 496) (bound : depth ≤ 3312)
    (body : ∀ z, atSnap s (linked (pcAt base i) t) z → At E target z →
      ∃ l u, Run E l z u ∧ At E (pcAt base (i+1)) u ∧ R u ∧ CalleeSavedEq z u ∧
        MemAgreeOn (Protected t.sp k n depth) z u)
    (post : ∀ u w, atSnap s w u → Effect t k n w → R u → Q w) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (holds s Q) := by
  obtain ⟨imm,bl⟩ := link
  obtain ⟨word,code⟩ := entry
  rw [nextPC]
  apply Walk.OpStep.call im.good im.det bl code (by have := im.good.low _ _ code; omega)
  intro z atZ st
  obtain ⟨l,u,run,atU,r,saved,mem⟩ := body z st atZ
  obtain ⟨w,hw,eff⟩ := resumeView (k := k) (n := n) (depth := depth) fit bound st run saved mem
  rw [nextPC] at atU
  exact ⟨l,u,run,atU,w,post u w hw (unlinked eff) r,hw⟩

theorem linkRegs {i : Nat} (st : atSnap s (linked (pcAt base i) t) z) :
    gprAt z 0 = t.g[0] ∧ gprAt z 1 = t.g[1] ∧ gprAt z 2 = t.g[2] ∧
    gprAt z 30 = pcAt base (i+1) ∧ z.regs.SP_EL0 = t.sp := by
  refine ⟨?_,?_,?_,?_,st.2.2.1⟩ <;>
    rw [gprAt_of_atState st (by decide)] <;> simp [linked,nextPC]

variable [FieldLaw Fp]

structure JPost (s : State) (t : StateSnap) (k : Nat) (pt : AffPt Fp)
    (u : StateSnap) : Prop extends Effect t k 96 u where
  point : ∃ j, Jacobian s u.V (u.sp + BitVec.ofNat 64 k) j ∧
    GejCanonical j ∧ j.toJacPt.toAff = pt

structure APost (s : State) (t : StateSnap) (pt : AffPt Fp)
    (u : StateSnap) : Prop extends Effect t 40 72 u where
  point : ∃ a, Affine s u.V (u.sp + 40#64) a ∧ GeCanonical a ∧ a.toAffPt = pt

theorem jpost {k : Nat} {pt : AffPt Fp} (stack : ByteBudget E s t.sp 496)
    (fit : k+96 ≤ 496) (u : State) (w : StateSnap) (hw : atSnap s w u)
    (eff : Effect t k 96 w)
    (out : ∃ j, GejMemAt u (t.sp + BitVec.ofNat 64 k) j ∧ GejCanonical j ∧ j.toJacPt.toAff = pt) :
    JPost s t k pt w := by
  obtain ⟨j,mem,c,e⟩ := out
  rw [← eff.sp] at stack mem
  exact ⟨eff,j,jacobianRead stack k fit hw mem,c,e⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
