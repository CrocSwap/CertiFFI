/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifySetup

/-! Track the two scalar products, the public-key witness and the resulting affine point across words 42–78. -/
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

open Scalar.CtScInv (inverse)

structure Machine (E : Env) (base sc b fe : BitVec 64) [FieldLaw Fp] where
  im : Code E base
  tests : Tests E base sc
  imports : Imports E base sc
  ar : Arithmetic E base sc
  points : Points E base b fe
  bytes : Serialization E base fe

variable {α : Type} [FieldLaw Fp]

def Curve.pub (c : Curve α) (a : Values) := smul c.law a.key.val c.G
def Curve.left (c : Curve α) (a : Values) := smul c.law a.left.val c.G
def Curve.right (c : Curve α) (a : Values) := smul c.law a.right.val (c.pub a)
def Curve.sum (c : Curve α) (a : Values) := c.law.add (c.left a) (c.right a)

def HasJ (s : State) (t : StateSnap) (k : BitVec 64) (pt : AffPt Fp) :=
  ∃ j, Jacobian s t.V (t.sp + k) j ∧ GejCanonical j ∧ j.toJacPt.toAff = pt

def HasA (s : State) (t : StateSnap) (pt : AffPt Fp) :=
  ∃ x, Affine s t.V (t.sp + 40#64) x ∧ GeCanonical x ∧ x.toAffPt = pt

structure Context (E : Env) (base sc b fe : BitVec 64) (s : State) (v : StateSnap)
    (d : Input) (a : Values) [FieldLaw Fp] where
  machine : Machine E base sc b fe
  access : VerifyAccess E s v
  table : TableView s v (tableAddress b)
  computation : Computes d a

structure Stage42 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  key : Reads s t.V (t.sp + 400#64) a.key
  snd : Reads s t.V (t.sp + 304#64) a.snd
  msg : Reads s t.V (t.sp + 368#64) a.msg

structure Stage45 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  snd : Reads s t.V (t.sp + 304#64) a.snd
  msg : Reads s t.V (t.sp + 368#64) a.msg
  pubJ : HasJ s t 208#64 (curve.embed (curve.pub a))

structure Stage48 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  snd : Reads s t.V (t.sp + 304#64) a.snd
  msg : Reads s t.V (t.sp + 368#64) a.msg
  pub : HasA s t (curve.embed (curve.pub a))

structure Stage51 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  w : Reads s t.V (t.sp + 304#64) a.w
  msg : Reads s t.V (t.sp + 368#64) a.msg
  pub : HasA s t (curve.embed (curve.pub a))

structure Stage55 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  w : Reads s t.V (t.sp + 304#64) a.w
  left : Reads s t.V (t.sp + 368#64) a.left
  pub : HasA s t (curve.embed (curve.pub a))

structure Stage59 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  left : Reads s t.V (t.sp + 368#64) a.left
  right : Reads s t.V (t.sp + 400#64) a.right
  pub : HasA s t (curve.embed (curve.pub a))

structure Stage62 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  right : Reads s t.V (t.sp + 400#64) a.right
  pub : HasA s t (curve.embed (curve.pub a))
  first : HasJ s t 208#64 (curve.embed (curve.left a))

structure Stage66 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  first : HasJ s t 208#64 (curve.embed (curve.left a))
  second : HasJ s t 112#64 (curve.embed (curve.right a))

structure Stage70 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  sumJ : HasJ s t 208#64 (curve.embed (curve.sum a))

structure Stage73 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  sum : HasA s t (curve.embed (curve.sum a))

structure Stage76 (s : State) (v : StateSnap) (a : Values) (curve : Curve α)
    (t : StateSnap) : Prop where
  common : Common s v a t
  out : ∃ x, GeCanonical x ∧ x.toAffPt = curve.embed (curve.sum a) ∧
    ReadOK s t.V (t.sp + 104#64) 8 x.inf ∧ ScalarBuffer s t.V (t.sp + 8#64) (encoded x.x)

def Compared (s : State) (v : StateSnap) (a : Values) (curve : Curve α) (t : StateSnap) :=
  ∃ x, GeCanonical x ∧ x.toAffPt = curve.embed (curve.sum a) ∧
    Compare s v (scFromBytes (encoded x.x)).1 a.r x.inf a.flag t

variable {E : Env} {base sc b fe : BitVec 64} {s : State} {v t : StateSnap}
  {a : Values} {d : Input} {curve : Curve α}

theorem startMiddle (c : Computes d a) (h : Decoded s v d t) (curve : Curve α) :
    Stage42 s v a curve t := by
  refine ⟨⟨h.live,h.x21,h.x20.trans c.valid,?_⟩,?_,?_,?_⟩
  · rw [← c.r]; exact h.r
  · rw [← c.key]; exact h.key
  · rw [← c.snd]; exact h.snd
  · rw [← c.msg]; exact h.msg

theorem join44 (ctx : Context E base sc b fe s v d a) (h : Stage42 s v a curve t) :
    Contract E (pcAt base 42) (pcAt base 45) (atSnap s t) (holds s (Stage45 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup44 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  have run := genCall m.im m.points curve ctx.access h₀.live ctx.table 44 (by decide)
    50 (by decide) dst src (r.read _ h.key)
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · exact r.pass e.toEffect 304 (by decide) (by decide) h.snd
  · exact r.pass e.toEffect 368 (by decide) (by decide) h.msg
  · exact e.point

theorem join47 (ctx : Context E base sc b fe s v d a) (h : Stage45 s v a curve t) :
    Contract E (pcAt base 45) (pcAt base 48) (atSnap s t) (holds s (Stage48 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup47 (s := s) m.im t
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨j,hj,_,eq⟩ := h.pubJ
  have run := affineCall m.im m.points ctx.access h₀.live 47 (by decide) dst src (r.jacobian hj)
  rw [eq] at run
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · exact r.pass e.toEffect 304 (by decide) (by decide) h.snd
  · exact r.pass e.toEffect 368 (by decide) (by decide) h.msg
  · exact e.point

theorem join50 (ctx : Context E base sc b fe s v d a) (h : Stage48 s v a curve t) :
    Contract E (pcAt base 48) (pcAt base 51) (atSnap s t) (holds s (Stage51 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup50 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  have run := invert m.im m.ar ctx.access h₀.live dst src (r.read _ h.snd)
  rw [ctx.computation.inv] at run
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · rw [e.sp]; exact e.result
  · exact r.pass e.toEffect 368 (by decide) (by decide) h.msg
  · obtain ⟨q,hq,cq,eq⟩ := h.pub
    exact ⟨q,r.passAffine e.toEffect (by decide) hq,cq,eq⟩

theorem join54 (ctx : Context E base sc b fe s v d a) (h : Stage51 s v a curve t) :
    Contract E (pcAt base 51) (pcAt base 55) (atSnap s t) (holds s (Stage55 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src,rhs⟩ := setup54 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨z,run,e⟩ := multiply m.im m.ar ctx.access h₀.live 54 (by decide)
    46 368 (by decide) (by decide) dst src rhs (r.read _ h.msg) (r.read _ h.w)
  rw [ctx.computation.left] at e
  refine establish run ?_
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · exact r.pass e.toEffect 304 (by decide) (by decide) h.w
  · rw [e.sp]; exact e.result
  · obtain ⟨q,hq,cq,eq⟩ := h.pub
    exact ⟨q,r.passAffine e.toEffect (by decide) hq,cq,eq⟩

theorem join58 (ctx : Context E base sc b fe s v d a) (h : Stage55 s v a curve t) :
    Contract E (pcAt base 55) (pcAt base 59) (atSnap s t) (holds s (Stage59 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src,rhs⟩ := setup58 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨z,run,e⟩ := multiply m.im m.ar ctx.access h₀.live 58 (by decide)
    50 336 (by decide) (by decide) dst src rhs h₀.r (r.read _ h.w)
  rw [ctx.computation.right] at e
  refine establish run ?_
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · exact r.pass e.toEffect 368 (by decide) (by decide) h.left
  · rw [e.sp]; exact e.result
  · obtain ⟨q,hq,cq,eq⟩ := h.pub
    exact ⟨q,r.passAffine e.toEffect (by decide) hq,cq,eq⟩

theorem join61 (ctx : Context E base sc b fe s v d a) (h : Stage59 s v a curve t) :
    Contract E (pcAt base 59) (pcAt base 62) (atSnap s t) (holds s (Stage62 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup61 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  have run := genCall m.im m.points curve ctx.access h₀.live ctx.table 61 (by decide)
    46 (by decide) dst src (r.read _ h.left)
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_,?_⟩
  · exact r.pass e.toEffect 400 (by decide) (by decide) h.right
  · obtain ⟨q,hq,cq,eq⟩ := h.pub
    exact ⟨q,r.passAffine e.toEffect (by decide) hq,cq,eq⟩
  · exact e.point

theorem join65 (ctx : Context E base sc b fe s v d a) (h : Stage62 s v a curve t) :
    Contract E (pcAt base 62) (pcAt base 66) (atSnap s t) (holds s (Stage66 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src,rhs⟩ := setup65 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨q,hq,cq,eq⟩ := h.pub
  have run := multCall m.im m.points curve ctx.access h₀.live dst src rhs (r.affine hq) cq
    (curve.pub a) eq.symm (r.read _ h.right)
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_,?_⟩
  · obtain ⟨j,hj,cj,ej⟩ := h.first
    exact ⟨j,r.passJacobian e.toEffect hj,cj,ej⟩
  · exact e.point

theorem join69 (ctx : Context E base sc b fe s v d a) (h : Stage66 s v a curve t) :
    Contract E (pcAt base 66) (pcAt base 70) (atSnap s t) (holds s (Stage70 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src,rhs⟩ := setup69 (s := s) m.im t
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨j,hj,cj,ej⟩ := h.first
  obtain ⟨l,hl,cl,el⟩ := h.second
  have hl' : Jacobian s u.V (u.sp + 112#64) l := by rw [r.sp,r.mem]; exact hl
  have run := addCall m.im m.points ctx.access h₀.live dst src rhs (r.jacobian hj) cj hl' cl
  rw [ej,el,← curve.add] at run
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_⟩
  · exact e.point

theorem join72 (ctx : Context E base sc b fe s v d a) (h : Stage70 s v a curve t) :
    Contract E (pcAt base 70) (pcAt base 73) (atSnap s t) (holds s (Stage73 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup72 (s := s) m.im t
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨j,hj,_,eq⟩ := h.sumJ
  have run := affineCall m.im m.points ctx.access h₀.live 72 (by decide) dst src (r.jacobian hj)
  rw [eq] at run
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_⟩
  · exact e.point

theorem join75 (ctx : Context E base sc b fe s v d a) (h : Stage73 s v a curve t) :
    Contract E (pcAt base 73) (pcAt base 76) (atSnap s t) (holds s (Stage76 s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup75 (s := s) m.im t
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨x,hx,cx,eq⟩ := h.sum
  have run := serialize m.im m.points.image.fe m.bytes ctx.access h₀.live dst src (r.affine hx).x
  refine Contract.conseq (fun _ h => h) run ?_
  rintro y ⟨z,e,hz⟩
  refine ⟨z,?_,hz⟩
  refine ⟨h₀.after e.toEffect (by decide) (by decide),?_⟩
  · refine ⟨x,cx,eq,?_,e.bytes⟩
    rw [e.sp]
    have inf := (r.affine hx).inf
    rw [BitVec.add_assoc] at inf
    exact transfer inf (e.locals 104 8 (by decide) (by decide))

theorem join78 (ctx : Context E base sc b fe s v d a) (h : Stage76 s v a curve t) :
    Contract E (pcAt base 76) (pcAt base 79) (atSnap s t) (holds s (Compared s v a curve)) := by
  have m := ctx.machine
  obtain ⟨u,step,r,dst,src⟩ := setup78 (s := s) m.im t h.common.live.fp
  have h₀ := h.common.setup r
  refine Contract.seq step ?_
  obtain ⟨x,cx,eq,ri,buf⟩ := h.out
  have srcBytes : ScalarBuffer s u.V u.g[1] (encoded x.x) := by rw [src,r.sp,r.mem]; exact buf
  have stack := h₀.live.stack ctx.access
  obtain ⟨z,run,e⟩ := importAt m.im m.imports 78 (by decide) stack 38 (by decide) dst _ srcBytes
  have mem : z.V = put u.V (u.sp + 304#64) (scFromBytes (encoded x.x)).1 := e.mem
  refine establish run ⟨x,cx,eq,h₀.live.write e.toRestored 304 (by decide) _ mem,?_,?_,?_,
    (e.regs 20 (by decide) (by decide)).trans h₀.valid,(e.regs 21 (by decide) (by decide)).trans h₀.one⟩
  · rw [e.sp,mem]; exact putHere stack 304 (by decide) _ _
  · rw [e.sp,mem]; exact h₀.r.move (putOther _ _ _ 304 336 32 (by decide) (by decide) (by decide))
  · rw [e.sp,mem,r.sp,r.mem]
    exact transfer ri (putOther _ _ _ 304 104 8 (by decide) (by decide) (by decide))

theorem middle (ctx : Context E base sc b fe s v d a) (curve : Curve α) (h : Decoded s v d t) :
    Contract E (pcAt base 42) (pcAt base 79) (atSnap s t) (holds s (Compared s v a curve)) := by
  refine Contract.seq (join44 ctx (startMiddle ctx.computation h curve)) (fromHolds ?_)
  intro _ h47
  refine Contract.seq (join47 ctx h47) (fromHolds ?_)
  intro _ h50
  refine Contract.seq (join50 ctx h50) (fromHolds ?_)
  intro _ h54
  refine Contract.seq (join54 ctx h54) (fromHolds ?_)
  intro _ h58
  refine Contract.seq (join58 ctx h58) (fromHolds ?_)
  intro _ h61
  refine Contract.seq (join61 ctx h61) (fromHolds ?_)
  intro _ h65
  refine Contract.seq (join65 ctx h65) (fromHolds ?_)
  intro _ h69
  refine Contract.seq (join69 ctx h69) (fromHolds ?_)
  intro _ h72
  refine Contract.seq (join72 ctx h72) (fromHolds ?_)
  intro _ h75
  refine Contract.seq (join75 ctx h75) (fromHolds ?_)
  exact fun _ h => join78 ctx h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
