/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScAdd
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPoints
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyEffect
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv

/-! Attempt computes r*d, inverts k in place, and multiplies the inverse by r*d+z. -/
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

open Scalar.CtScMul (Disjoint64 ct_sc_mul_ret_contract)
open Scalar.CtScInv (inverse revDisj)
set_option maxRecDepth 40000

open V (Written writeResult Reads)

structure Arithmetic (E : Env) (base sc : BitVec 64) : Prop where
  code : Scalar.CtScInv.Code E sc sc sc
  invRet : E.code (Gen.CtScInvBlocks.pcAt sc 331) retX30Word
  inv : ∃ w imm, BlSite E (pcAt base 58) (Gen.CtScInvBlocks.pcAt sc 0) w imm
  mul : ∀ i : Nat, i = 51 ∨ i = 62 →
    ∃ w imm, BlSite E (pcAt base i) (Gen.CtScMulBlocks.pcAt sc 0) w imm

variable {E : Env} {s : State} {v t : StateSnap} {base sc : BitVec 64} {x y : Limbs4}

theorem scalarOutput (stack : ByteBudget E s t.sp 496) (k : Nat) (fit : 8*k+32 ≤ 496) :
    Scalar.CtScInv.Output E s (t.sp + BitVec.ofNat 64 (8*k)) := by
  refine ⟨stack.write _ _ (by omega),stack.align8_at k,?_,?_⟩
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]; exact stack.write _ _ (by omega)
  · rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*k+16=8*(k+2) by omega]
    exact stack.align8_at (k+2)

private theorem scalarResult (t : StateSnap) (pc : BitVec 64)
    (stack : ByteBudget E s t.sp 496) (k n : Nat) (fit : k+32 ≤ 400) (depth : n ≤ 3312)
    (r : Vector (BitVec 64) 31) (T : Walk.Bytes) (a : Limbs4)
    (saved : ∀ i (hi : i < 31), 19 ≤ i → r[i] = (t.g.setIfInBounds 30 pc)[i])
    (scratch : ∀ q, Disjoint64 (t.sp + (-BitVec.ofNat 64 n)) n q 1 → T q = t.V q) :
    Written s t k a ⟨r,t.sp,none,Scalar.CtScMul.patchLimbs4 T (t.sp + BitVec.ofNat 64 k) a⟩ := by
  refine writeResult (t := t)
    (u := ⟨r,t.sp,none,Scalar.CtScMul.patchLimbs4 T (t.sp + BitVec.ofNat 64 k) a⟩)
    ⟨rfl,?_⟩ stack n k depth (by omega) a T ?_ rfl
  · intro j lo hi
    simpa (disch := omega) using saved j.val j.isLt lo
  · intro q h
    apply scratch
    intro j hj
    have eq : j = 0 := by omega
    subst j
    rw [BitVec.add_zero,show t.sp + -BitVec.ofNat 64 n = t.sp - BitVec.ofNat 64 n by bv_omega]
    exact h

theorem invert (im : Code E base) (ar : Arithmetic E base sc)
    (access : AttemptAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 296#64) (src : t.g[1] = t.sp + 296#64)
    (rd : Reads s t.V (t.sp + 296#64) x) :
    Contract E (pcAt base 58) (pcAt base 59) (atSnap s t)
      (holds s (Written s t 296 (inverse x))) := by
  obtain ⟨w,imm,link⟩ := ar.inv
  let g := t.g.setIfInBounds 30 (pcAt base 58 + 4#64)
  have x0 : g[0] = t.sp + 296#64 := by simp [g,dst]
  have x1 : g[1] = t.sp + 296#64 := by simp [g,src]
  have lr : g[30] = pcAt base 59 := by simp [g,nextPC base 58]
  have stack := live.nested access 512 175 (by decide)
  have stk : ByteBudget E s (t.sp + (-512#64)) 512 := by
    rw [show t.sp + (-512#64) = t.sp - 512#64 by bv_omega]; exact stack
  have wr := (stk.write 480 8 (by decide)).1
  rw [show t.sp + (-512#64) + BitVec.ofNat 64 480 = t.sp + (-32#64) by bv_omega] at wr
  have sep : Disjoint64 (t.sp + (-512#64)) 512 (t.sp + 296#64) 32 := by
    intro j hj; bv_omega
  have ret : RetSite E (Gen.CtScInvBlocks.pcAt sc 331) g[30] := by
    rw [lr]; exact ⟨ar.invRet,im.code.2 59 (by decide),im.low 59 (by decide)⟩
  have frame := live.stack access
  have body := Scalar.CtScInv.ct_sc_inv_ret_contract ar.code g t.sp none t.V x
    stk.toStackBudget wr (by rw [x1]; exact ⟨rd.lo,rd.hi⟩)
    (by rw [x0]; exact scalarOutput frame 37 (by decide)) (by rw [x1]; exact sep)
    (by rw [x0]; exact sep) ret
  rw [lr] at body
  have run := Scalar.callSnap (fl := t.fl) (g := t.g) im.good im.det link (nextPC base 58).symm body
  refine Contract.conseq (fun _ a => a) run ?_
  rintro z ⟨r,T,saved,untouched,hz⟩
  rw [x0] at hz
  exact ⟨_,scalarResult t (pcAt base 58 + 4#64) frame 296 512 (by decide) (by decide)
    r T (inverse x) saved untouched,hz⟩

private theorem slices (sp : BitVec 64) (k : Nat) (fit : k+32 ≤ 496) :
    let a := sp + BitVec.ofNat 64 k
    Disjoint64 (sp + (-48#64)) 16 a 16 ∧
    Disjoint64 (sp + (-32#64)) 16 a 16 ∧
    Disjoint64 (sp + (-48#64)) 16 (a + 16#64) 16 ∧
    Disjoint64 (sp + (-32#64)) 16 (a + 16#64) 16 ∧
    Disjoint64 (sp + (-16#64)) 16 (a + 16#64) 16 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro j hj <;> bv_omega

theorem multiply (im : Code E base) (ar : Arithmetic E base sc)
    (access : AttemptAccess E s v) (live : Live s v t)
    (i : Nat) (site : i = 51 ∨ i = 62)
    (k a b : Nat) (fit : 8*k+32 ≤ 400) (fitA : a+32 ≤ 400) (fitB : b+32 ≤ 400)
    (dst : t.g[0] = t.sp + BitVec.ofNat 64 (8*k))
    (src : t.g[1] = t.sp + BitVec.ofNat 64 a) (rhs : t.g[2] = t.sp + BitVec.ofNat 64 b)
    (rd : Reads s t.V (t.sp + BitVec.ofNat 64 a) x) (ry : Reads s t.V (t.sp + BitVec.ofNat 64 b) y) :
    ∃ u, Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u) ∧
      Written s t (8*k) (scMul x y) u := by
  obtain ⟨_,_,link⟩ := ar.mul i site
  have small : i+1 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
  obtain ⟨w,resume⟩ := im.code.2 _ small
  let g := t.g.setIfInBounds 30 (pcAt base i + 4#64)
  have x0 : g[0] = t.sp + BitVec.ofNat 64 (8*k) := by simp [g,dst]
  have x1 : g[1] = t.sp + BitVec.ofNat 64 a := by simp [g,src]
  have x2 : g[2] = t.sp + BitVec.ofNat 64 b := by simp [g,rhs]
  have lr : g[30] = pcAt base (i+1) := by simp [g,nextPC]
  have budget := live.nested access 112 200 (by decide)
  have stk : Scalar.CtScSqrN.SqrNStackOK E s t.sp := by
    apply Scalar.CtScSqrN.SqrNStackOK.ofBudget
    rw [show t.sp + (-112#64) = t.sp - 112#64 by bv_omega]
    exact budget.toStackBudget
  have stack := live.stack access
  have out := scalarOutput stack k (by omega)
  obtain ⟨a0,a1,a2,a3,a4⟩ := slices t.sp a (by omega)
  obtain ⟨b0,_,b2,b3,b4⟩ := slices t.sp b (by omega)
  obtain ⟨d0,_,d2,_,_⟩ := slices t.sp (8*k) (by omega)
  obtain ⟨r,saved,body⟩ := ct_sc_mul_ret_contract E im.good im.det s sc ar.code.mulCode g t.sp none t.V
    _ _ _ _ w x y resume (im.low _ small) x0 x1 x2 lr stk.hSpAl stk.hWr4.toWriteOK stk.hWr5 stk.hWr6
    stk.hWr4.normal stk.hWr5.normal stk.hWr6.normal
    stk.hWr4.access.low stk.hWr5.access.low stk.hWr6.access.low
    b0 a0 a1 b2 b3 b4 a2 a3 a4 (revDisj d0) (revDisj d2)
    ry.lo ry.hi rd.lo rd.hi out.lo out.al out.hi out.ah
  have run := Scalar.callSnap (fl := t.fl) (g := t.g) im.good im.det link (nextPC base i).symm body
  let T := Scalar.CtScMul.patchStack48 t.V t.sp g[24] g[23] g[22] g[21] g[20] g[19]
  exact ⟨_,run,scalarResult t (pcAt base i + 4#64) stack (8*k) 112 fit (by decide)
    r T (scMul x y) saved (Scalar.CtScInv.stack48 g)⟩

structure Addition (E : Env) (base sc : BitVec 64) : Prop where
  code : Gen.CtScAddBlocks.CodeAt E sc
  link : ∃ w imm, BlSite E (pcAt base 55) (Gen.CtScAddBlocks.pcAt sc 0) w imm

theorem addCall (im : Code E base) (ar : Addition E base sc)
    (access : AttemptAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 200#64) (src : t.g[1] = t.sp + 200#64)
    (rhs : t.g[2] = t.sp + 328#64)
    (rd : Reads s t.V (t.sp + 200#64) x) (ry : Reads s t.V (t.sp + 328#64) y)
    (cx : x.val < scN) (cy : y.val < scN) :
    ∃ u, Contract E (pcAt base 55) (pcAt base 56) (atSnap s t) (atSnap s u) ∧
      Written s t 200 (scAdd x y) u := by
  obtain ⟨_,_,link⟩ := ar.link
  let g := t.g.setIfInBounds 30 (pcAt base 55 + 4#64)
  have stack := live.stack access
  have out := scalarOutput stack 25 (by decide)
  obtain ⟨r,f,saved,body⟩ := Scalar.CtScAdd.ct_sc_add_contract E im.good im.det s sc
    ar.code g t.sp none t.V (t.sp + 200#64) (t.sp + 200#64) (t.sp + 328#64) x y cx cy
    (by simp [g,dst]) (by simp [g,src]) (by simp [g,rhs])
    rd.lo rd.hi ry.lo ry.hi out.lo out.al out.hi out.ah
  have lr : r[30] = pcAt base 56 := by rw [saved 30 (by decide) (by decide),nextPC base 55]; simp [g]
  have ret : RetSite E (Gen.CtScAddBlocks.pcAt sc 54) (pcAt base 56) :=
    ⟨ar.code 54 (by decide),im.code.2 56 (by decide),im.low 56 (by decide)⟩
  have full := Scalar.retSnap im.good im.det body ret lr
  have run := Scalar.callSnap (fl := t.fl) (g := t.g) im.good im.det link (nextPC base 55).symm full
  exact ⟨_,run,scalarResult t (pcAt base 55 + 4#64) stack 200 0 (by decide) (by decide)
    r t.V (scAdd x y) saved (fun _ _ => rfl)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
