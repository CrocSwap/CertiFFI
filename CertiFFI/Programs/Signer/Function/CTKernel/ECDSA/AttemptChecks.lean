/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptDecode
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Check the key and nonce and prepare the generator multiplication. -/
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

open V (delta TestedWord)

structure Step (t u : StateSnap) : Prop where
  sp : u.sp = t.sp
  mem : u.V = t.V
  fp : u.g[29] = t.g[29]
  out : u.g[19] = t.g[19]

theorem Frame.step (h : Frame s v t) (r : Step t u) : Frame s v u := by
  refine ⟨⟨r.sp.trans h.sp,?_⟩,?_,r.out.trans h.out,?_⟩
  · intro q b; rw [r.mem]; exact h.frame q b
  · rw [r.fp,r.sp,h.fp]
  · rw [r.mem,r.sp]; exact h.saves

theorem Step.read {x : Limbs4} (r : Step t u) (i : BitVec 64)
    (h : Reads s t.V (t.sp + i) x) : Reads s u.V (u.sp + i) x := by
  rw [r.sp,r.mem]; exact h

theorem testStep {b : BitVec 64} (r : TestedWord t b u) : Step t u :=
  ⟨r.sp,r.mem,r.regs 29 (by decide) (by decide),r.regs 19 (by decide) (by decide)⟩

private theorem one (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0#1,0#2,1#16,21#5⟩ g = 1#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,21⟩ (Vector.replicate 31 0) = _
  decide +kernel

theorem setup21 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 21) (pcAt base 24) (atSnap s t) (atSnap s u) ∧
      Step t u ∧ u.g[0] = u.sp + 360#64 ∧
      u.g[20] = t.g[20] ∧ u.g[21] = 1#64 ∧ u.g[22] = 1#64 - t.g[22] := by
  refine ⟨block3_out base t.g t.sp t.fl t.V,
    block3 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,⟨rfl,rfl,?_,?_⟩,(testArgs24 base h.fp),?_⟩
    <;> simp (disch := decide) [block3_out,b3_g_24,b3_g_23,b3_g_22,delta,read64,one]

theorem setup25 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 25) (pcAt base 28) (atSnap s t) (atSnap s u) ∧
      Step t u ∧ u.g[0] = u.sp + 296#64 ∧
      u.g[21] = t.g[21] ∧ u.g[22] = t.g[22] ∧ u.g[23] = t.g[21] - t.g[0] ∧ u.g[24] = t.g[21] - t.g[20] := by
  refine ⟨block4_out base t.g t.sp t.fl t.V,
    block4 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,⟨rfl,rfl,?_,?_⟩,(testArgs28 base h.fp),?_⟩
    <;> simp (disch := decide) [block4_out,b4_g_28,b4_g_27,b4_g_26,delta,read64]

theorem setup29 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 29) (pcAt base 32) (atSnap s t) (atSnap s u) ∧
      Step t u ∧ u.g[0] = u.sp + 104#64 ∧
      u.g[1] = u.sp + 296#64 ∧ u.g[21] = t.g[21] ∧ u.g[22] = t.g[22] ∧ u.g[23] = t.g[23] ∧ u.g[24] = t.g[24] ∧ u.g[25] = t.g[21] - t.g[0] := by
  refine ⟨block5_out base t.g t.sp t.fl t.V,
    block5 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,⟨rfl,rfl,?_,?_⟩,(genArgs base h.fp).1,(genArgs base h.fp).2,?_⟩
    <;> simp (disch := decide) [block5_out,b5_g_32,b5_g_31,b5_g_30,delta,read64]

def nonzero (x : Limbs4) : BitVec 64 := 1#64 - (if x.val = 0 then 1#64 else 0#64)

structure Validity (d k : Octets) (t : StateSnap) : Prop where
  one : t.g[21] = 1#64
  dRange : t.g[22] = 1#64 - (scFromBytes d).2
  dNZ : t.g[23] = nonzero (scFromBytes d).1
  kRange : t.g[24] = 1#64 - (scFromBytes k).2
  kNZ : t.g[25] = nonzero (scFromBytes k).1

structure At32 (s : State) (v : StateSnap) (d k m : Octets) (t : StateSnap) : Prop where
  frame : Frame s v t
  valid : Validity d k t
  dst : t.g[0] = t.sp + 104#64
  src : t.g[1] = t.sp + 296#64
  key : Reads s t.V (t.sp + 360#64) (scFromBytes d).1
  nonce : Reads s t.V (t.sp + 296#64) (scFromBytes k).1
  msg : Reads s t.V (t.sp + 328#64) (scFromBytes m).1

theorem checks {d k m : Octets} (im : Code E base) (sites : Tests E base sc)
    (h : Decoded s v d k m t) :
    Contract E (pcAt base 21) (pcAt base 32) (atSnap s t) (holds s (At32 s v d k m)) := by
  obtain ⟨a,r1,e1,p1,n1,o1,d1⟩ := setup21 im h.frame
  have rd := e1.read _ h.key
  have zd := zeroCall im sites 24 (by decide) (x := (scFromBytes d).1)
    (t := a) (s := s) (by rw [p1]; exact rd)
  refine Contract.seq (r1.seq zd) (fromHolds ?_)
  intro b hb
  have e2 := testStep hb
  have fb := (h.frame.step e1).step e2
  obtain ⟨c,r3,e3,p3,o3,d3,z3,n3⟩ := setup25 im fb
  have rn := e3.read _ (e2.read _ (e1.read _ h.nonce))
  have zk := zeroCall im sites 28 (by decide) (x := (scFromBytes k).1)
    (t := c) (s := s) (by rw [p3]; exact rn)
  refine Contract.seq (r3.seq zk) (fromHolds ?_)
  intro y hy
  have e4 := testStep hy
  have fy := (fb.step e3).step e4
  obtain ⟨z,r5,e5,p5,s5,o5,d5,z5,n5,k5⟩ := setup29 im fy
  refine establish (t := z) r5 ⟨fy.step e5,⟨?_,?_,?_,?_,?_⟩,p5,s5,?_,?_,?_⟩
  · exact o5.trans ((hy.regs 21 (by decide) (by decide)).trans (o3.trans ((hb.regs 21 (by decide) (by decide)).trans o1)))
  · rw [d5,hy.regs ⟨22,by decide⟩ (by decide) (by decide),d3,hb.regs ⟨22,by decide⟩ (by decide) (by decide),d1,h.keyFlag]
  · rw [z5,hy.regs ⟨23,by decide⟩ (by decide) (by decide),z3,hb.regs ⟨21,by decide⟩ (by decide) (by decide),o1,hb.value]
    rfl
  · rw [n5,hy.regs ⟨24,by decide⟩ (by decide) (by decide),n3,hb.regs ⟨21,by decide⟩ (by decide) (by decide),o1,
      hb.regs ⟨20,by decide⟩ (by decide) (by decide),n1,h.nonceFlag]
  · rw [k5,hy.regs ⟨21,by decide⟩ (by decide) (by decide),o3,hb.regs ⟨21,by decide⟩ (by decide) (by decide),o1,hy.value]
    rfl
  · exact e5.read _ (e4.read _ (e3.read _ (e2.read _ rd)))
  · exact e5.read _ (e4.read _ rn)
  · exact e5.read _ (e4.read _ (e3.read _ (e2.read _ (e1.read _ h.msg))))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
