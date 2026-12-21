/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyLinks

/-! Read each nested call, its target and its continuation from the same mapped symbols. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region
open IsaWitness.Forms.Impl.Forms
open Linked Gen

variable {E : Env} {root : BitVec 64}

structure FieldSymbols (E : Env) (root : BitVec 64) : Prop where
  feNorm : mapped E root fieldUnit CtFeNorm.entry CtFeNorm.count CtFeNorm.words
  feCmov : mapped E root fieldUnit CtFeCmov.entry CtFeCmov.count CtFeCmov.words
  feIsZero : mapped E root fieldUnit CtFeIsZero.entry CtFeIsZero.count CtFeIsZero.words
  feAdd : mapped E root fieldUnit CtFeAdd.entry CtFeAdd.count CtFeAdd.words
  feSub : mapped E root fieldUnit CtFeSub.entry CtFeSub.count CtFeSub.words
  feMul : mapped E root fieldUnit CtFeMul.entry CtFeMul.count CtFeMul.words
  feSqr : mapped E root fieldUnit CtFeSqr.entry CtFeSqr.count CtFeSqr.words
  feSqrN : mapped E root fieldUnit CtFeSqrN.entry CtFeSqrN.count CtFeSqrN.words
  feInv : mapped E root fieldUnit CtFeInv.entry CtFeInv.count CtFeInv.words

structure PointSymbols (E : Env) (root : BitVec 64) : Prop extends FieldSymbols E root where
  ecmultGen : mapped E root pointUnit CtEcmultGen.entry CtEcmultGen.count CtEcmultGen.words
  ecmult : mapped E root pointUnit CtEcmult.entry CtEcmult.count CtEcmult.words
  tableSelect : mapped E root pointUnit CtTableSelect.entry CtTableSelect.count CtTableSelect.words
  geCmov : mapped E root pointUnit CtGeCmov.entry CtGeCmov.count CtGeCmov.words
  gejCmov : mapped E root pointUnit CtGejCmov.entry CtGejCmov.count CtGejCmov.words
  gejDouble : mapped E root pointUnit CtGejDouble.entry CtGejDouble.count CtGejDouble.words
  gejAddGe : mapped E root pointUnit CtGejAddGe.entry CtGejAddGe.count CtGejAddGe.words
  gejAdd : mapped E root pointUnit CtGejAdd.entry CtGejAdd.count CtGejAdd.words
  gejToAffine : mapped E root pointUnit CtGejToAffine.entry CtGejToAffine.count CtGejToAffine.words

variable {unit dst e f : BitVec 64} {n m : Nat} {w z : Nat → BitVec 32}

theorem covered (a : mapped E root unit e n w) (indices : List Nat)
    (ok : indices.all (fun i => decide (i < n)) = true) :
    (∀ i ∈ indices, E.code (root + unit + e + BitVec.ofNat 64 (4 * i)) (w i)) ∧
      (∀ i < n, ∃ x, E.code (root + unit + e + BitVec.ofNat 64 (4 * i)) x) :=
  ⟨fun i hi => a i (of_decide_eq_true (List.all_eq_true.mp ok _ hi)),fun i hi => ⟨_,a i hi⟩⟩

theorem group (good : E.Safe) (a : mapped E root unit e n w) (b : mapped E root dst f m z)
    (sites : List Nat) (nonempty : 0 < m)
    (ok : sites.all (fun i => decide (i < n) &&
      callCheck (offset unit e i) (offset dst f 0) (w i)) = true) :
    ∀ i ∈ sites, ∃ word imm, Walk.CalleeFrame.BlSite E (root + unit + e + BitVec.ofNat 64 (4 * i))
      (root + dst + f + BitVec.ofNat 64 (4 * 0)) word imm := by
  intro i hi
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hi)
  exact asSite good (direct a i (of_decide_eq_true row.1) row.2) ⟨_,b 0 nonempty⟩

def ecSite (a : mapped E root unit e n w) (b : mapped E root dst f m z)
    (i : Nat) (ok : decide (i+1 < n ∧ 0 < m) &&
      callCheck (offset unit e i) (offset dst f 0) (w i) = true) :
    EC.BlSite E (root + unit + e + BitVec.ofNat 64 (4 * i))
      (root + dst + f + BitVec.ofNat 64 (4 * 0)) := by
  have row := Bool.and_eq_true_iff.mp ok
  have h := of_decide_eq_true row.1
  have site := direct (unit' := dst) (entry' := f) a i (by omega) row.2
  have bl := Classical.choose_spec site
  refine ⟨_,_,_,bl.code,b 0 h.2,?_,bl.continues,bl.safe,bl.form,rfl,?_⟩
  · rw [BitVec.add_assoc (root + unit + e),← BitVec.ofNat_add,
        show 4 * i + 4 = 4 * (i + 1) by omega]
    exact ⟨_,a _ h.1⟩
  · intro s pc
    simp only [Branch.BL.target,pc]
    exact bl.dest

abbrev Route := Nat × BitVec 64 × BitVec 64

def routesOk (entry : BitVec 64) (words : Nat → BitVec 32) (xs : List Route) :=
  xs.all fun (i,u,f) => callCheck (offset pointUnit entry i) (offset u f 0) (words i)

def route {e f dst : BitVec 64} {w z : Nat → BitVec 32} {n m : Nat} {xs : List Route}
    (a : mapped E root pointUnit e n w) (b : mapped E root dst f m z)
    (ok : routesOk e w xs = true) (i j : Nat) (hj : j < xs.length)
    (eq : xs[j] = (i,dst,f)) (bounds : i+1 < n ∧ 0 < m) :
    EC.BlSite E (root + pointUnit + e + BitVec.ofNat 64 (4 * i))
      (root + dst + f + BitVec.ofNat 64 (4 * 0)) := by
  apply ecSite a b i
  have member : (i,dst,f) ∈ xs := eq ▸ List.getElem_mem hj
  unfold routesOk at ok
  have checked := List.all_eq_true.mp ok _ member
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounds,checked⟩


end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
