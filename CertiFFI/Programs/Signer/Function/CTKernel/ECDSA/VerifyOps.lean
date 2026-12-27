/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPointCall

/-! Compose the two generator multiplies, the two affine conversions, the variable-base multiply and the addition. -/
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

variable {E : Env} {base b fe : BitVec 64} {s : State} {v t : StateSnap}
  {α : Type} [FieldLaw Fp] {x : Limbs4} {j l : GejVal} {a : GeVal}

theorem genCall (im : Code E base) (pt : Points E base b fe) (curve : Curve α)
    (access : VerifyAccess E s v) (live : Live s v t) (table : TableView s v (tableAddress b))
    (i : Nat) (site : i = 44 ∨ i = 61)
    (k : Nat) (fit : 8*k+32 ≤ 432)
    (dst : t.g[0] = t.sp + 208#64) (src : t.g[1] = t.sp + BitVec.ofNat 64 (8*k))
    (rd : Reads s t.V (t.sp + BitVec.ofNat 64 (8*k)) x) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t)
      (holds s (JPost s t 208 (curve.embed (smul curve.law x.val curve.G)))) := by
  have small : i+1 < Gen.CtEcdsaVerifyKey.count := by unfold Gen.CtEcdsaVerifyKey.count; omega
  refine pointCall (k := 208) (n := 96) (depth := 1200) im small (pt.gen i site)
    (pt.image.codeEcmultGen.2 0 (by decide)) (by decide) (by decide) ?_
    (jpost (live.stack access) (by decide))
  intro z st atZ
  obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
  have stack := carryBudget (live.stack access) st.1
  have child := carryBudget (live.nested access 1200 132 (by decide)) st.1
  have run := linkedGen (s := z) (r := t.sp + 208#64) (k := t.sp + BitVec.ofNat 64 (8*k))
    pt.compat im.good im.det pt.image pt.fermat curve.law curve.embed curve.zero curve.add
    curve.G curve.generator x (Protected t.sp 208 96 1200)
    (by rw [sp]; exact child) (pointSlot (k := 26) stack (by decide)).2
    (table.actual (live.link _) st) (fieldSlot stack k (by omega)).1
    (by rw [sp]; exact disjoint _ 208 96 1200 (by decide) (by decide))
    (by rw [sp]; exact table.away live)
    (by rw [sp]; exact disjoint _ (8*k) 32 1200 (by omega) (by decide))
    (im.code.2 _ small) (fun _ h => h.1) (fun _ h => h.2.1)
    (by rw [sp]; exact fun _ h => h.2.2)
  exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,lr,rd.actual (t := linked (pcAt base i) t) st⟩

theorem affineCall (im : Code E base) (pt : Points E base b fe)
    (access : VerifyAccess E s v) (live : Live s v t)
    (i : Nat) (site : i = 47 ∨ i = 72)
    (dst : t.g[0] = t.sp + 40#64) (src : t.g[1] = t.sp + 208#64)
    (rd : Jacobian s t.V (t.sp + 208#64) j) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t)
      (holds s (APost s t j.toJacPt.toAff)) := by
  have small : i+1 < Gen.CtEcdsaVerifyKey.count := by unfold Gen.CtEcdsaVerifyKey.count; omega
  refine pointCall (k := 40) (n := 72) (depth := 496)
    (R := fun u => ∃ a, GeMemAt u (t.sp + 40#64) a ∧ GeCanonical a ∧ a.toAffPt = j.toJacPt.toAff)
    im small (pt.affine i site) (pt.image.codeGejToAffine.2 0 (by decide))
    (by decide) (by decide) ?_ ?_
  · intro z st atZ
    obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
    have stack := carryBudget (live.stack access) st.1
    have child := carryBudget (live.nested access 496 176 (by decide)) st.1
    have run := linkedAffine (s := z) (r := t.sp + 40#64) (x := t.sp + 208#64)
      pt.compat im.good im.det pt.image pt.fermat j (Protected t.sp 40 72 496)
      (by rw [sp]; exact child) (pointSlot (k := 26) stack (by decide)).1 (affineOutput stack)
      (by rw [sp]; exact disjoint _ 40 72 496 (by decide) (by decide))
      (by rw [sp]; exact disjoint _ 208 96 496 (by decide) (by decide))
      (slots _ 40 72 208 96 (by decide) (by decide) (by decide))
      (im.code.2 _ small) (fun _ h => h.1) (fun _ h => h.2.1)
      (by rw [sp]; exact fun _ h => h.2.2)
    exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,lr,rd.actual (t := linked (pcAt base i) t) st⟩
  · rintro u w hw eff ⟨a,mem,ca,e⟩
    have stack := live.stack access
    rw [← eff.sp] at stack mem
    exact ⟨eff,a,affineRead stack 40 (by decide) hw mem,ca,e⟩

theorem multCall (im : Code E base) (pt : Points E base b fe) (curve : Curve α)
    (access : VerifyAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 112#64) (src : t.g[1] = t.sp + 40#64)
    (scalar : t.g[2] = t.sp + 400#64)
    (ra : Affine s t.V (t.sp + 40#64) a) (ca : GeCanonical a)
    (point : α) (hp : curve.embed point = a.toAffPt)
    (rd : Reads s t.V (t.sp + 400#64) x) :
    Contract E (pcAt base 65) (pcAt base 66) (atSnap s t)
      (holds s (JPost s t 112 (curve.embed (smul curve.law x.val point)))) := by
  refine pointCall (i := 65) (k := 112) (n := 96) (depth := 1232) im (by decide) pt.mult
    (pt.image.codeEcmult.2 0 (by decide)) (by decide) (by decide) ?_
    (jpost (live.stack access) (by decide))
  intro z st atZ
  obtain ⟨h0,h1,h2,lr,sp⟩ := linkRegs st
  have stack := carryBudget (live.stack access) st.1
  have child := carryBudget (live.nested access 1232 130 (by decide)) st.1
  have run := linkedMult (s := z) (r := t.sp + 112#64) (x := t.sp + 40#64) (k := t.sp + 400#64)
    pt.compat im.good im.det pt.image pt.fermat curve.law curve.embed curve.zero curve.add
    a ca point hp x (Protected t.sp 112 96 1232)
    (by rw [sp]; exact child) (pointSlot (k := 14) stack (by decide)).2
    (affineOutput stack).point (fieldSlot stack 50 (by decide)).1
    (by intro l hl; rw [BitVec.add_assoc,← BitVec.ofNat_add]; exact stack.normal _ (by omega))
    (affineOutput stack).aligned
    (by rw [sp]; exact disjoint _ 112 96 1232 (by decide) (by decide))
    (by rw [sp]; exact disjoint _ 40 72 1232 (by decide) (by decide))
    (by rw [sp]; exact disjoint _ 400 32 1232 (by decide) (by decide))
    (im.code.2 66 (by decide)) (fun _ h => h.1) (fun _ h => h.2.1)
    (by rw [sp]; exact fun _ h => h.2.2)
  exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,h2.trans scalar,lr,
    ra.actual (t := linked (pcAt base 65) t) st,rd.actual (t := linked (pcAt base 65) t) st⟩

theorem addCall (im : Code E base) (pt : Points E base b fe)
    (access : VerifyAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 208#64) (src : t.g[1] = t.sp + 208#64)
    (rhs : t.g[2] = t.sp + 112#64)
    (rj : Jacobian s t.V (t.sp + 208#64) j) (cj : GejCanonical j)
    (rl : Jacobian s t.V (t.sp + 112#64) l) (cl : GejCanonical l) :
    Contract E (pcAt base 69) (pcAt base 70) (atSnap s t)
      (holds s (JPost s t 208 (affAdd j.toJacPt.toAff l.toJacPt.toAff))) := by
  refine pointCall (i := 69) (k := 208) (n := 96) (depth := 976) im (by decide) pt.add
    (pt.image.codeGejAdd.2 0 (by decide)) (by decide) (by decide) ?_
    (jpost (live.stack access) (by decide))
  intro z st atZ
  obtain ⟨h0,h1,h2,lr,sp⟩ := linkRegs st
  have stack := carryBudget (live.stack access) st.1
  have child := carryBudget (live.nested access 976 146 (by decide)) st.1
  have run := linkedAddPoint (s := z) (r := t.sp + 208#64) (x := t.sp + 208#64) (y := t.sp + 112#64)
    pt.compat im.good im.det pt.image pt.fermat j l (Protected t.sp 208 96 976) cj cl
    (by rw [sp]; exact child) (pointSlot (k := 26) stack (by decide)).2
    (pointSlot (k := 26) stack (by decide)).1 (pointSlot (k := 14) stack (by decide)).1
    (by rw [sp]; exact disjoint _ 208 96 976 (by decide) (by decide))
    (by rw [sp]; exact disjoint _ 208 96 976 (by decide) (by decide))
    (by rw [sp]; exact disjoint _ 112 96 976 (by decide) (by decide))
    (im.code.2 70 (by decide)) (fun _ h => h.1) (fun _ h => h.2.1)
    (by rw [sp]; exact fun _ h => h.2.2)
  exact run z atZ ⟨rfl,h0.trans dst,h1.trans src,h2.trans rhs,lr,
    rj.actual (t := linked (pcAt base 69) t) st,rl.actual (t := linked (pcAt base 69) t) st⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
