/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptArgs
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Carry the recovered point and the validity checks across scalar arithmetic. -/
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

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

structure Carry (s : State) (v : StateSnap) (d k : Octets) (a : GeVal) (t : StateSnap) : Prop where
  frame : Frame s v t
  affine : Affine s t.V (t.sp + 32#64) a
  r : Reads s t.V (t.sp + 264#64) (scFromBytes (encoded a.x)).1
  ov : t.g[20] = (scFromBytes (encoded a.x)).2
  dRange : t.g[22] = 1#64 - (scFromBytes d).2
  dNZ : t.g[23] = nonzero (scFromBytes d).1
  kRange : t.g[24] = 1#64 - (scFromBytes k).2
  kNZ : t.g[25] = nonzero (scFromBytes k).1
  finite : t.g[26] = 1#64 - a.inf
  rNZ : t.g[27] = nonzero (scFromBytes (encoded a.x)).1

theorem Carry.after (h : Carry s v d k a t) (e : Effect t i n u)
    (sep : i+n ≤ 264 ∨ 296 ≤ i) (far : 104 ≤ i ∨ i+n ≤ 32) (fit : i+n ≤ 400) :
    Carry s v d k a u := by
  refine ⟨h.frame.after e fit,preservePoint e far h.affine,e.move 264 (by decide) (by omega) h.r,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · exact (e.regs 20 (by decide) (by decide)).trans h.ov
  · exact (e.regs 22 (by decide) (by decide)).trans h.dRange
  · exact (e.regs 23 (by decide) (by decide)).trans h.dNZ
  · exact (e.regs 24 (by decide) (by decide)).trans h.kRange
  · exact (e.regs 25 (by decide) (by decide)).trans h.kNZ
  · exact (e.regs 26 (by decide) (by decide)).trans h.finite
  · exact (e.regs 27 (by decide) (by decide)).trans h.rNZ

theorem Carry.setup (h : Carry s v d k a t) (e : Setup t u i 0)
    (exc : i = 0 ∨ i = 21 ∨ i = 28) : Carry s v d k a u := by
  refine ⟨h.frame.step e.toStep,?_,e.toStep.read _ h.r,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e.sp,e.mem]; exact h.affine
  · exact (e.regs ⟨20,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.ov
  · exact (e.regs ⟨22,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.dRange
  · exact (e.regs ⟨23,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.dNZ
  · exact (e.regs ⟨24,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.kRange
  · exact (e.regs ⟨25,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.kNZ
  · exact (e.regs ⟨26,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.finite
  · exact (e.regs ⟨27,by decide⟩ (by decide) (by decide) (by simp; omega) (by decide)).trans h.rNZ

theorem tested {b : BitVec 64} (h : V.TestedWord t b u) : Effect t 0 0 u := by
  refine ⟨h.toRestored,?_,?_⟩
  · intro _ _ _ _ _ _; rw [h.mem]
  · intro _ _; rw [h.mem]

structure At51 (s : State) (v : StateSnap) (d k m : Octets) (a : GeVal) (t : StateSnap) : Prop
    extends Carry s v d k a t where
  one : t.g[21] = 1#64
  dst : t.g[0] = t.sp + 200#64
  src : t.g[1] = t.sp + 264#64
  rhs : t.g[2] = t.sp + 360#64
  key : Reads s t.V (t.sp + 360#64) (scFromBytes d).1
  nonce : Reads s t.V (t.sp + 296#64) (scFromBytes k).1
  msg : Reads s t.V (t.sp + 328#64) (scFromBytes m).1

theorem checkR (im : Code E base) (sites : Tests E base sc)
    (acc : AttemptAccess E s v) (h : Context s v d k m t)
    (ar : Affine s t.V (t.sp + 32#64) a) (rd : Reads s t.V (t.sp + 264#64) (scFromBytes (encoded a.x)).1)
    (ov : t.g[0] = (scFromBytes (encoded a.x)).2) :
    Contract E (pcAt base 42) (pcAt base 51) (atSnap s t) (holds s (At51 s v d k m a)) := by
  have inf := ar.inf
  rw [BitVec.add_assoc] at inf
  obtain ⟨x,r1,e1,p1,rx,finite⟩ := setup42 im h.frame (h.frame.toLive.stack acc) a.inf inf
  have zr := zeroCall im sites 46 (by decide) (t := x) (s := s) (x := (scFromBytes (encoded a.x)).1)
    (by rw [p1]; exact e1.toStep.read _ rd)
  refine Contract.seq (r1.seq zr) (fromHolds ?_)
  intro y hy
  have e2 := testStep hy
  have fy := (h.frame.step e1.toStep).step e2
  obtain ⟨z,r3,e3,d3,p3,b3,nz⟩ := setup47 im fy
  have saved (j : Fin 31) (lo : 21 ≤ j.val) (hi : j.val ≤ 25) : z.g[j.val] = t.g[j.val] :=
    (e3.regs j (by omega) (by omega) (by omega) (by omega)).trans
      ((hy.regs j (by omega) (by omega)).trans (e1.regs j (by omega) (by omega) (by omega) (by omega)))
  have move {w : Limbs4} {p : BitVec 64} (r : Reads s t.V (t.sp + p) w) :
      Reads s z.V (z.sp + p) w := e3.toStep.read _ (e2.read _ (e1.toStep.read _ r))
  refine establish (t := z) r3 ⟨⟨fy.step e3.toStep,?_,move rd,?_,
    (saved 22 (by decide) (by decide)).trans h.valid.dRange,
    (saved 23 (by decide) (by decide)).trans h.valid.dNZ,
    (saved 24 (by decide) (by decide)).trans h.valid.kRange,
    (saved 25 (by decide) (by decide)).trans h.valid.kNZ,?_,?_⟩,
    (saved 21 (by decide) (by decide)).trans h.valid.one,d3,p3,b3,move h.key,move h.nonce,move h.msg⟩
  · rw [e3.mem,e3.sp,e2.mem,e2.sp,e1.mem,e1.sp]; exact ar
  · exact (e3.regs 20 (by decide) (by decide) (by decide) (by decide)).trans
      ((hy.regs 20 (by decide) (by decide)).trans (rx.trans ov))
  · rw [h.valid.one] at finite
    exact (e3.regs 26 (by decide) (by decide) (by decide) (by decide)).trans
      ((hy.regs 26 (by decide) (by decide)).trans finite)
  · have one : y.g[21] = 1#64 := (hy.regs 21 (by decide) (by decide)).trans
      ((e1.regs 21 (by decide) (by decide) (by decide) (by decide)).trans h.valid.one)
    rw [nz,one,hy.value]; rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
