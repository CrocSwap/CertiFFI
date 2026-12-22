/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyLinks

/-! Obtain the shared inverse code contract from the three mapped scalar routines. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


open CertiFFI.Card Walk.OpStep Walk.Region Walk.CalleeFrame Walk
open IsaWitness.Forms.Impl.Forms
open Linked Gen
variable {E : Env} {root : BitVec 64}

structure InverseSymbols (E : Env) (root : BitVec 64) : Prop where
  inv : mapped E root scalarUnit CtScInv.entry CtScInv.count CtScInv.words
  sq : mapped E root scalarUnit CtScSqrN.entry CtScSqrN.count CtScSqrN.words
  mul : mapped E root scalarUnit CtScMul.entry CtScMul.count CtScMul.words

private def child (i : Nat) :=
  if 8 ≤ i ∧ i % 2 = 0 then CtScSqrN.entry else CtScMul.entry

private def invCheck (i : Nat) :=
  callCheck (offset scalarUnit CtScInv.entry (14 + 4 * i))
    (offset scalarUnit (child i) 0) (CtScInv.words (14 + 4 * i))

private theorem invChecks : (List.range 78).all invCheck = true := by decide +kernel

private theorem scalarLink {pc dst : BitVec 64} (good : E.Safe)
    (link : ∃ imm, Link E pc dst imm) (entry : ∃ w, E.code dst w) :
    ∃ imm, Scalar.CtScSqrN.BlSiteOK E pc dst imm := by
  obtain ⟨w,imm,h⟩ := asSite good link entry
  exact ⟨imm,by rw [← h.enc] at h; exact h⟩

private theorem invSite (good : E.Safe) (a : InverseSymbols E root) (i : Nat) (hi : i < 78) :
    ∃ imm, Scalar.CtScSqrN.BlSiteOK E (CtScInvBlocks.pcAt (root + scalarUnit) (14 + 4 * i))
      (if 8 ≤ i ∧ i % 2 = 0 then CtScSqrNBlocks.pcAt (root + scalarUnit) 0
       else CtScMulBlocks.pcAt (root + scalarUnit) 0) imm := by
  have ok := List.all_eq_true.mp invChecks i (List.mem_range.mpr hi)
  have link := direct (unit' := scalarUnit) (entry' := child i) a.inv (14 + 4 * i)
    (by change 14 + 4 * i < 332; omega) ok
  unfold child at link
  split
  · rename_i h
    rw [ite_eq_left h] at link
    exact scalarLink good link ⟨_,a.sq 0 (by decide)⟩
  · rename_i h
    rw [ite_eq_right h] at link
    exact scalarLink good link ⟨_,a.mul 0 (by decide)⟩

private theorem instructionLow {pc : BitVec 64} {w : BitVec 32} (good : E.Safe)
    (hw : E.code pc w) : pc.toNat < 2^55 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (good.low _ _ hw)

theorem inverseCodeOfSymbols (good : E.Safe) (det : CodeDet E.code) (a : InverseSymbols E root) :
    Scalar.CtScInv.Code E (root + scalarUnit) (root + scalarUnit) (root + scalarUnit) := by
  refine ⟨good,det,⟨?_,fun i hi => ⟨_,a.inv i hi⟩⟩,a.mul,
    ⟨?_,fun i hi => ⟨_,a.sq i hi⟩⟩,a.sq 24 (by decide),?_,instructionLow good (a.sq 15 (by decide)),
    ?_,?_,invSite good a,?_⟩
  · have h : CtScInvBlocks.blockIndices.all (fun i => decide (i < CtScInv.count)) = true :=
      by decide +kernel
    exact fun i hi => a.inv i (of_decide_eq_true (List.all_eq_true.mp h i hi))
  · have h : CtScSqrNBlocks.blockIndices.all (fun i => decide (i < CtScSqrN.count)) = true :=
      by decide +kernel
    exact fun i hi => a.sq i (of_decide_eq_true (List.all_eq_true.mp h i hi))
  · exact scalarLink good (direct (unit' := scalarUnit) (entry' := CtScMul.entry)
      a.sq 14 (by decide) (by decide +kernel)) ⟨_,a.mul 0 (by decide)⟩
  · rw [Table.destination,CtScSqrNBlocks.pcAt,BitVec.add_assoc (root + scalarUnit + CtScSqrN.entry)]
    exact instructionLow good (a.sq 17 (by decide))
  · rw [Table.destination,CtScSqrNBlocks.pcAt,BitVec.add_assoc (root + scalarUnit + CtScSqrN.entry)]
    exact instructionLow good (a.sq 11 (by decide))
  · intro i hi
    exact instructionLow good (a.inv (15 + 4 * i) (by change 15 + 4 * i < 332; omega))

theorem inverseCode (t : Linked.Image E root) (a : InverseSymbols E root) :
    Scalar.CtScInv.Code E (root + scalarUnit) (root + scalarUnit) (root + scalarUnit) :=
  inverseCodeOfSymbols t.good t.det a

theorem inverseRet (a : InverseSymbols E root) :
    E.code (CtScInvBlocks.pcAt (root + scalarUnit) 331) retX30Word :=
  a.inv 331 (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
