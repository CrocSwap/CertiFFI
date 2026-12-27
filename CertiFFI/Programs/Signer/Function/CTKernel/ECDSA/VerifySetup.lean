/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyScalar

/-! The middle of verify_key keeps x20, x21, and the original r across every call. -/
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

structure Values where
  key : Limbs4
  r : Limbs4
  snd : Limbs4
  msg : Limbs4
  w : Limbs4
  left : Limbs4
  right : Limbs4
  flag : BitVec 64

structure Computes (d : Input) (a : Values) : Prop where
  key : (scFromBytes d.key).1 = a.key
  r : (scFromBytes d.r).1 = a.r
  snd : (scFromBytes d.s).1 = a.snd
  msg : (scFromBytes d.msg).1 = a.msg
  inv : inverse a.snd = a.w
  left : scMul a.msg a.w = a.left
  right : scMul a.r a.w = a.right
  valid : d.valid = a.flag

private theorem namedValue {β : Type} (x : β) : ∃ y, x = y := ⟨x,rfl⟩

theorem computes (d : Input) : ∃ a, Computes d a := by
  obtain ⟨key,hk⟩ := namedValue (scFromBytes d.key).1
  obtain ⟨r,hr⟩ := namedValue (scFromBytes d.r).1
  obtain ⟨snd,hs⟩ := namedValue (scFromBytes d.s).1
  obtain ⟨msg,hm⟩ := namedValue (scFromBytes d.msg).1
  obtain ⟨w,hw⟩ := namedValue (inverse snd)
  obtain ⟨l,hl⟩ := namedValue (scMul msg w)
  obtain ⟨z,hz⟩ := namedValue (scMul r w)
  obtain ⟨f,hf⟩ := namedValue d.valid
  exact ⟨⟨key,r,snd,msg,w,l,z,f⟩,hk,hr,hs,hm,hw,hl,hz,hf⟩

structure Common (s : State) (v : StateSnap) (a : Values) (t : StateSnap) : Prop where
  live : Live s v t
  one : t.g[21] = 1#64
  valid : t.g[20] = a.flag
  r : Reads s t.V (t.sp + 336#64) a.r

structure Setup (t u : StateSnap) : Prop extends Restored t u where
  mem : u.V = t.V

variable {E : Env} {base sc b fe : BitVec 64} {s : State} {v t u z : StateSnap}
  {a : Values} {k n : Nat}

theorem Common.setup (h : Common s v a t) (r : Setup t u) : Common s v a u := by
  refine ⟨h.live.same r.toRestored r.mem,(r.regs 21 (by decide) (by decide)).trans h.one,
    (r.regs 20 (by decide) (by decide)).trans h.valid,?_⟩
  rw [r.sp,r.mem]; exact h.r

theorem Common.after (h : Common s v a t) (r : Effect t k n u) (fit : k+n ≤ 432)
    (sep : 368 ≤ k ∨ k+n ≤ 336) : Common s v a u :=
  ⟨h.live.after r fit,(r.regs 21 (by decide) (by decide)).trans h.one,
    (r.regs 20 (by decide) (by decide)).trans h.valid,r.move 336 (by decide) sep h.r⟩

theorem Setup.read {x : Limbs4} (r : Setup t u) (i : BitVec 64)
    (h : Reads s t.V (t.sp + i) x) : Reads s u.V (u.sp + i) x := by
  rw [r.sp,r.mem]; exact h

theorem Setup.pass {x : Limbs4} (r : Setup t u) (e : Effect u k n z) (i : Nat)
    (fit : i+32 ≤ 496) (sep : i+32 ≤ k ∨ k+n ≤ i)
    (h : Reads s t.V (t.sp + BitVec.ofNat 64 i) x) :
    Reads s z.V (z.sp + BitVec.ofNat 64 i) x :=
  e.move i fit sep (r.read _ h)

theorem Setup.affine {x : GeVal} (r : Setup t u) (h : Affine s t.V (t.sp + 40#64) x) :
    Affine s u.V (u.sp + 40#64) x := by rw [r.sp,r.mem]; exact h

theorem Setup.jacobian {x : GejVal} (r : Setup t u) (h : Jacobian s t.V (t.sp + 208#64) x) :
    Jacobian s u.V (u.sp + 208#64) x := by rw [r.sp,r.mem]; exact h

theorem Setup.passAffine {x : GeVal} (r : Setup t u) (e : Effect u k n z) (sep : 112 ≤ k)
    (h : Affine s t.V (t.sp + 40#64) x) : Affine s z.V (z.sp + 40#64) x := by
  have f := r.affine h
  rw [e.sp]
  refine ⟨f.x.move (e.locals 40 32 (by decide) (by omega)),?_,?_⟩
  · apply f.y.move
    rw [BitVec.add_assoc]
    exact e.locals 72 32 (by decide) (by omega)
  · apply transfer f.inf
    rw [BitVec.add_assoc]
    exact e.locals 104 8 (by decide) (by omega)

theorem Setup.passJacobian {x : GejVal} (r : Setup t u) (e : Effect u 112 96 z)
    (h : Jacobian s t.V (t.sp + 208#64) x) : Jacobian s z.V (z.sp + 208#64) x := by
  have f := r.jacobian h
  rw [e.sp]
  refine ⟨f.x.move (e.locals 208 32 (by decide) (by decide)),?_,?_⟩
  · apply f.y.move
    rw [BitVec.add_assoc]
    exact e.locals 240 32 (by decide) (by decide)
  · apply f.z.move
    rw [BitVec.add_assoc]
    exact e.locals 272 32 (by decide) (by decide)

theorem setup44 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 42) (pcAt base 44) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 208#64 ∧ u.g[1] = u.sp + 400#64 := by
  have st : (block8_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block8_out]
  refine ⟨block8_out base t.g t.sp t.fl t.V,
    block8 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep8 base t.g t.sp t.fl t.V j lo⟩,by simp only [block8_out]⟩,?_⟩
  rw [st]
  exact args8 base t.g t.sp t.fl t.V fp

theorem setup47 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 45) (pcAt base 47) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 40#64 ∧ u.g[1] = u.sp + 208#64 := by
  have st : (block9_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block9_out]
  refine ⟨block9_out base t.g t.sp t.fl t.V,
    block9 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep9 base t.g t.sp t.fl t.V j lo⟩,by simp only [block9_out]⟩,?_⟩
  rw [st]
  exact args9 base t.g t.sp t.fl t.V

theorem setup50 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 48) (pcAt base 50) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 304#64 ∧ u.g[1] = u.sp + 304#64 := by
  have st : (block10_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block10_out]
  refine ⟨block10_out base t.g t.sp t.fl t.V,
    block10 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep10 base t.g t.sp t.fl t.V j lo⟩,by simp only [block10_out]⟩,?_⟩
  rw [st]
  exact args10 base t.g t.sp t.fl t.V fp

theorem setup54 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 51) (pcAt base 54) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 368#64 ∧ u.g[1] = u.sp + 368#64 ∧ u.g[2] = u.sp + 304#64 := by
  have st : (block11_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block11_out]
  refine ⟨block11_out base t.g t.sp t.fl t.V,
    block11 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep11 base t.g t.sp t.fl t.V j lo⟩,by simp only [block11_out]⟩,?_⟩
  rw [st]
  exact args11 base t.g t.sp t.fl t.V fp

theorem setup58 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 55) (pcAt base 58) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 400#64 ∧ u.g[1] = u.sp + 336#64 ∧ u.g[2] = u.sp + 304#64 := by
  have st : (block12_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block12_out]
  refine ⟨block12_out base t.g t.sp t.fl t.V,
    block12 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep12 base t.g t.sp t.fl t.V j lo⟩,by simp only [block12_out]⟩,?_⟩
  rw [st]
  exact args12 base t.g t.sp t.fl t.V fp

theorem setup61 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 59) (pcAt base 61) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 208#64 ∧ u.g[1] = u.sp + 368#64 := by
  have st : (block13_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block13_out]
  refine ⟨block13_out base t.g t.sp t.fl t.V,
    block13 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep13 base t.g t.sp t.fl t.V j lo⟩,by simp only [block13_out]⟩,?_⟩
  rw [st]
  exact args13 base t.g t.sp t.fl t.V fp

theorem setup65 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 62) (pcAt base 65) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 112#64 ∧ u.g[1] = u.sp + 40#64 ∧ u.g[2] = u.sp + 400#64 := by
  have st : (block14_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block14_out]
  refine ⟨block14_out base t.g t.sp t.fl t.V,
    block14 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep14 base t.g t.sp t.fl t.V j lo⟩,by simp only [block14_out]⟩,?_⟩
  rw [st]
  exact args14 base t.g t.sp t.fl t.V fp

theorem setup69 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 66) (pcAt base 69) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 208#64 ∧ u.g[1] = u.sp + 208#64 ∧ u.g[2] = u.sp + 112#64 := by
  have st : (block15_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block15_out]
  refine ⟨block15_out base t.g t.sp t.fl t.V,
    block15 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep15 base t.g t.sp t.fl t.V j lo⟩,by simp only [block15_out]⟩,?_⟩
  rw [st]
  exact args15 base t.g t.sp t.fl t.V

theorem setup72 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 70) (pcAt base 72) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 40#64 ∧ u.g[1] = u.sp + 208#64 := by
  have st : (block16_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block16_out]
  refine ⟨block16_out base t.g t.sp t.fl t.V,
    block16 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep16 base t.g t.sp t.fl t.V j lo⟩,by simp only [block16_out]⟩,?_⟩
  rw [st]
  exact args16 base t.g t.sp t.fl t.V

theorem setup75 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 73) (pcAt base 75) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 8#64 ∧ u.g[1] = u.sp + 40#64 := by
  have st : (block17_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block17_out]
  refine ⟨block17_out base t.g t.sp t.fl t.V,
    block17 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep17 base t.g t.sp t.fl t.V j lo⟩,by simp only [block17_out]⟩,?_⟩
  rw [st]
  exact args17 base t.g t.sp t.fl t.V

theorem setup78 (im : Code E base) (t : StateSnap) (fp : t.g[29] = t.sp + 432#64) :
    ∃ u, Contract E (pcAt base 76) (pcAt base 78) (atSnap s t) (atSnap s u) ∧
      Setup t u ∧ u.g[0] = u.sp + 304#64 ∧ u.g[1] = u.sp + 8#64 := by
  have st : (block18_out base t.g t.sp t.fl t.V).sp = t.sp := by simp only [block18_out]
  refine ⟨block18_out base t.g t.sp t.fl t.V,
    block18 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨st,fun j lo _ => keep18 base t.g t.sp t.fl t.V j lo⟩,by simp only [block18_out]⟩,?_⟩
  rw [st]
  exact args18 base t.g t.sp t.fl t.V fp

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
