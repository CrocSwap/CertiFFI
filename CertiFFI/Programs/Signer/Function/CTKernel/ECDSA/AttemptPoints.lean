/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPointCall

/-! Attempt words 32 and 35. The Jacobian output is eight-byte aligned at SP+104. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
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

open V (TableView Curve Effect Protected resumeView unlinked Reads Jacobian affineRead slots disjoint jpost JPost)
structure Code (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base

theorem Code.low {E : Env} {base : BitVec 64} (im : Code E base) (i : Nat)
    (hi : i < Gen.CtEcdsaAttempt.count) : (pcAt base i).toNat < 2^55 := by
  obtain ⟨w,h⟩ := im.code.2 i hi
  have := im.good.low _ _ h
  omega

structure Live (s : State) (v t : StateSnap) : Prop where
  sp : t.sp = v.sp - 496#64
  frame : ∀ q, beyond v.sp q → t.V q = v.V q

structure Points (E : Env) (base b fe : BitVec 64) [fl : FieldLaw Fp] where
  image : PointImage E b fe
  compat : FpCompat fl
  fermat : FermatP
  gen : ∃ imm, Link E (pcAt base 32) (Gen.CtEcmultGenBlocks.pcAt b 0) imm
  affine : ∃ imm, Link E (pcAt base 35) (Gen.CtGejToAffineBlocks.pcAt b 0) imm

variable {E : Env} {base b fe p : BitVec 64} {s z : State} {v t : StateSnap}

theorem nextPC (base : BitVec 64) (i : Nat) : pcAt base (i+1) = pcAt base i + 4#64 := by
  unfold pcAt
  bv_omega

theorem Live.link (h : Live s v t) (pc : BitVec 64) : Live s v (linked pc t) :=
  ⟨h.sp,h.frame⟩

theorem Live.stack (h : Live s v t) (a : AttemptAccess E s v) : ByteBudget E s t.sp 496 := by
  have localFrame := a.stack.slice 207 496 (by decide)
  rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*207) = t.sp by rw [h.sp]; bv_omega] at localFrame
  exact localFrame

theorem Live.nested (h : Live s v t) (a : AttemptAccess E s v) (n j : Nat)
    (fit : 16*j+n = 3312) : ByteBudget E s (t.sp - BitVec.ofNat 64 n) n := by
  have child := a.stack.slice j n (by omega)
  rw [h.sp]
  rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*j) =
    v.sp - 496#64 - BitVec.ofNat 64 n by
    have e := congrArg (BitVec.ofNat 64) fit
    rw [BitVec.ofNat_add] at e
    bv_omega] at child
  exact child

theorem tableActual (h : TableView s v p) (live : Live s v t)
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

theorem tableAway (h : TableView s v p) (live : Live s v t) :
    DisjointRange p (15*72) (t.sp - 1200#64) 1200 := by
  intro q inside
  have far := h.sep q inside
  rw [show v.sp = t.sp + 496#64 by rw [live.sp]; bv_omega] at far
  have lo := V.nestedOutside far 1200 (by decide)
  rintro ⟨i,hi,rfl⟩
  bv_omega

theorem affineOutput (stack : ByteBudget E s p 496) : AffineOutput E s (p + 32#64) := by
  refine ⟨(pointSlot (k := 4) stack (by decide : 8*4+72 ≤ 496)).1,?_,?_,?_⟩
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 32 + 32 * i = 8*(4+4 * i) by omega]
    exact (fieldSlot stack _ (by omega)).2.toFeWriteAccess
  · rw [BitVec.add_assoc]; exact (stack.write 96 8 (by decide)).1
  · rw [BitVec.add_assoc]; exact stack.align8_at 12

theorem pointCall {i k n depth : Nat} {target : BitVec 64} {R : State → Prop}
    {Q : StateSnap → Prop} (im : Code E base) (_small : i+1 < Gen.CtEcdsaAttempt.count)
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

variable {α : Type} [FieldLaw Fp] {x : Limbs4} {j : GejVal}

structure APost (s : State) (t : StateSnap) (pt : AffPt Fp)
    (u : StateSnap) : Prop extends Effect t 32 72 u where
  point : ∃ a, V.Affine s u.V (u.sp + 32#64) a ∧ GeCanonical a ∧ a.toAffPt = pt

theorem genCall (im : Code E base) (pt : Points E base b fe) (curve : Curve α)
    (access : AttemptAccess E s v) (live : Live s v t) (table : TableView s v (tableAddress b))
    (dst : t.g[0] = t.sp + 104#64) (src : t.g[1] = t.sp + 296#64)
    (rd : Reads s t.V (t.sp + 296#64) x) :
    Contract E (pcAt base 32) (pcAt base 33) (atSnap s t)
      (holds s (JPost s t 104 (curve.embed (smul curve.law x.val curve.G)))) := by
  have small : 33 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
  refine pointCall (i := 32) (k := 104) (n := 96) (depth := 1200) im small pt.gen
    (pt.image.codeEcmultGen.2 0 (by decide)) (by decide) (by decide) ?_
    (jpost (live.stack access) (by decide))
  intro z st atZ
  obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
  have stack := carryBudget (live.stack access) st.1
  have child := carryBudget (live.nested access 1200 132 (by decide)) st.1
  have run := linkedGen (s := z) (r := t.sp + 104#64) (k := t.sp + 296#64)
    pt.compat im.good im.det pt.image pt.fermat curve.law curve.embed curve.zero curve.add
    curve.G curve.generator x (Protected t.sp 104 96 1200)
    (by rw [sp]; exact child) (pointSlot (k := 13) stack (by decide)).2
    (tableActual table (live.link _) st) (fieldSlot stack 37 (by decide)).1
    (by rw [sp]; exact disjoint _ 104 96 1200 (by decide) (by decide))
    (by rw [sp]; exact tableAway table live)
    (by rw [sp]; exact disjoint _ 296 32 1200 (by decide) (by decide))
    (im.code.2 _ small) (fun _ h => h.1) (fun _ h => h.2.1)
    (by rw [sp]; exact fun _ h => h.2.2)
  exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,lr,rd.actual (t := linked (pcAt base 32) t) st⟩

theorem affineCall (im : Code E base) (pt : Points E base b fe)
    (access : AttemptAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 32#64) (src : t.g[1] = t.sp + 104#64)
    (rd : Jacobian s t.V (t.sp + 104#64) j) :
    Contract E (pcAt base 35) (pcAt base 36) (atSnap s t)
      (holds s (APost s t j.toJacPt.toAff)) := by
  have small : 36 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
  refine pointCall (i := 35) (k := 32) (n := 72) (depth := 496)
    (R := fun u => ∃ a, GeMemAt u (t.sp + 32#64) a ∧ GeCanonical a ∧ a.toAffPt = j.toJacPt.toAff)
    im small pt.affine (pt.image.codeGejToAffine.2 0 (by decide))
    (by decide) (by decide) ?_ ?_
  · intro z st atZ
    obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
    have stack := carryBudget (live.stack access) st.1
    have child := carryBudget (live.nested access 496 176 (by decide)) st.1
    have run := linkedAffine (s := z) (r := t.sp + 32#64) (x := t.sp + 104#64)
      pt.compat im.good im.det pt.image pt.fermat j (Protected t.sp 32 72 496)
      (by rw [sp]; exact child) (pointSlot (k := 13) stack (by decide)).1 (affineOutput stack)
      (by rw [sp]; exact disjoint _ 32 72 496 (by decide) (by decide))
      (by rw [sp]; exact disjoint _ 104 96 496 (by decide) (by decide))
      (slots _ 32 72 104 96 (by decide) (by decide) (by decide))
      (im.code.2 _ small) (fun _ h => h.1) (fun _ h => h.2.1)
      (by rw [sp]; exact fun _ h => h.2.2)
    exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,lr,rd.actual (t := linked (pcAt base 35) t) st⟩
  · rintro u w hw eff ⟨a,mem,ca,e⟩
    have stack := live.stack access
    rw [← eff.sp] at stack mem
    exact ⟨eff,a,affineRead stack 32 (by decide) hw mem,ca,e⟩

omit [FieldLaw Fp] in
theorem genArgs (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block5_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 104#64 ∧ u.g[1] = u.sp + 296#64 := by
  dsimp only [block5_out]
  constructor
  · unfold b5_g_32 b5_g_31
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 30) _ _ 0 104]
    rfl
  · unfold b5_g_32 b5_g_31 b5_g_30
    rw [getElem_setIfInBounds_eq _ (by decide),subImm_gpr_val (pcAt base 31) _ _ 1 29 104 (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide),getElem_setIfInBounds_ne _ (by decide) (by decide)]
    change t.g[29] - 104#64 = _
    rw [fp]; bv_omega

omit [FieldLaw Fp] in
theorem affineArgs (base : BitVec 64) (t : StateSnap) :
    let u := block6_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 32#64 ∧ u.g[1] = u.sp + 104#64 := by
  dsimp only [block6_out]
  constructor
  · unfold b6_g_35 b6_g_34
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 33) _ _ 0 32]
    rfl
  · unfold b6_g_35
    rw [getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 34) _ _ 1 104]
    rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
