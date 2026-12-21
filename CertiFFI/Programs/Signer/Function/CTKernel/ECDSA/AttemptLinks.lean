/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyImage
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptTests
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptSelect
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptOutput
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptNeg

/-! Check every call displacement in the attempt against its target symbol. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region Walk.CalleeFrame
open IsaWitness.Forms.Impl.Forms
open Linked Gen

open V (pointUnit fieldUnit asSite direct)
variable {E : Env} {root : BitVec 64}

theorem mappedCode (t : Linked.Image E root) : Code E (root + innerUnit) := by
  refine ⟨t.good,t.det,⟨?_,fun i hi => ⟨_,t.ecdsaAttempt i hi⟩⟩⟩
  · have h : CtEcdsaAttemptBlocks.blockIndices.all
        (fun i => decide (i < CtEcdsaAttempt.count)) = true := by decide +kernel
    exact fun i hi => t.ecdsaAttempt i (of_decide_eq_true (List.all_eq_true.mp h i hi))
theorem linkedSites (t : Linked.Image E root) (u f : BitVec 64) (sites : List Nat)
    (ok : sites.all (fun i => decide (i < CtEcdsaAttempt.count) &&
      callCheck (offset innerUnit CtEcdsaAttempt.entry i) (offset u f 0)
        (CtEcdsaAttempt.words i)) = true) :
    ∀ i ∈ sites, ∃ imm, Link E (CtEcdsaAttemptBlocks.pcAt (root + innerUnit) i)
      (root + u + f + BitVec.ofNat 64 (4 * 0)) imm := by
  intro i hi
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hi)
  exact direct t.ecdsaAttempt i (of_decide_eq_true row.1) row.2

theorem mappedTests (t : Linked.Image E root)
    (high : mapped E root scalarUnit CtScIsHigh.entry CtScIsHigh.count CtScIsHigh.words) :
    Tests E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨t.scIsZero,high,?_,?_⟩
  · have calls := linkedSites t scalarUnit CtScIsZero.entry [24, 28, 46, 64] (by decide +kernel)
    rintro i (rfl|rfl|rfl|rfl) <;>
      exact calls _ (by decide)
  · exact direct (unit' := scalarUnit) (entry' := CtScIsHigh.entry)
      t.ecdsaAttempt 67 (by decide) (by decide +kernel)

theorem mappedImports (t : Linked.Image E root) :
    Imports E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨t.scFromBytes,?_⟩
  have calls := linkedSites t scalarUnit CtScFromBytes.entry [12, 16, 20, 41] (by decide +kernel)
  rintro i (rfl|rfl|rfl|rfl) <;>
    exact asSite t.good (calls _ (by decide)) ⟨_,t.scFromBytes 0 (by decide)⟩

theorem mappedArithmetic (t : Linked.Image E root)
    (inv : Scalar.CtScInv.Code E (root + scalarUnit) (root + scalarUnit) (root + scalarUnit))
    (ret : E.code (CtScInvBlocks.pcAt (root + scalarUnit) 331) retX30Word) :
    Arithmetic E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨inv,ret,?_,?_⟩
  · exact asSite t.good (direct (unit' := scalarUnit) (entry' := CtScInv.entry)
      t.ecdsaAttempt 58 (by decide) (by decide +kernel)) (inv.inv.2 0 (by decide))
  · have calls := linkedSites t scalarUnit CtScMul.entry [51, 62] (by decide +kernel)
    rintro i (rfl|rfl) <;>
      exact asSite t.good (calls _ (by decide)) ⟨_,inv.mulCode 0 (by decide)⟩

theorem mappedBytes (t : Linked.Image E root)
    (p : PointImage E (root + pointUnit) (root + fieldUnit))
    (toBytes : mapped E root fieldUnit CtFeToBytes.entry CtFeToBytes.count CtFeToBytes.words) :
    Serialization E (root + innerUnit) (root + fieldUnit) := by
  refine ⟨fun i hi _ => toBytes i hi,?_,?_⟩
  · exact asSite t.good (direct (unit' := fieldUnit) (entry' := CtFeNorm.entry)
      toBytes 10 (by decide) (by decide +kernel)) ⟨_,p.fe.norm 0 (by decide)⟩
  · exact direct (unit' := fieldUnit) (entry' := CtFeToBytes.entry)
      t.ecdsaAttempt 38 (by decide) (by decide +kernel)

def mappedPoints (t : Linked.Image E root) (hp : Secp.CoprimeP) (hf : Secp.FermatP)
    (p : PointImage E (root + pointUnit) (root + fieldUnit)) :
    @Points E (root + innerUnit) (root + pointUnit) (root + fieldUnit) (fpFieldLaw hp) := by
  letI := fpFieldLaw hp
  refine ⟨p,Secp.compat hp,hf,?_,?_⟩
  · exact direct (unit' := pointUnit) (entry' := CtEcmultGen.entry)
      t.ecdsaAttempt 32 (by decide) (by decide +kernel)
  · exact direct (unit' := pointUnit) (entry' := CtGejToAffine.entry)
      t.ecdsaAttempt 35 (by decide) (by decide +kernel)

structure SymbolsAt (E : Env) (root : BitVec 64) : Prop extends V.SymbolsAt E root where
  add : mapped E root scalarUnit CtScAdd.entry CtScAdd.count CtScAdd.words
  neg : mapped E root scalarUnit CtScNeg.entry CtScNeg.count CtScNeg.words
  cmov : mapped E root scalarUnit CtScCmov.entry CtScCmov.count CtScCmov.words

theorem mappedAddition (t : Linked.Image E root) (s : SymbolsAt E root) :
    Addition E (root + innerUnit) (root + scalarUnit) := by
  exact ⟨s.add,asSite t.good (direct (unit' := scalarUnit) (entry' := CtScAdd.entry)
    t.ecdsaAttempt 55 (by decide) (by decide +kernel)) ⟨_,s.add 0 (by decide)⟩⟩

theorem mappedNegation (t : Linked.Image E root) (s : SymbolsAt E root) :
    Negation E (root + innerUnit) (root + scalarUnit) := by
  exact ⟨s.neg,direct (unit' := scalarUnit) (entry' := CtScNeg.entry)
    t.ecdsaAttempt 71 (by decide) (by decide +kernel)⟩

theorem mappedSelection (t : Linked.Image E root) (s : SymbolsAt E root) :
    Selection E (root + innerUnit) (root + scalarUnit) := by
  exact ⟨s.cmov,asSite t.good (direct (unit' := scalarUnit) (entry' := CtScCmov.entry)
    t.ecdsaAttempt 75 (by decide) (by decide +kernel)) ⟨_,s.cmov 0 (by decide)⟩⟩

theorem mappedOutput (t : Linked.Image E root) :
    OutputSites E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨t.scToBytes,?_⟩
  have calls := linkedSites t scalarUnit CtScToBytes.entry [105, 108] (by decide +kernel)
  rintro i (rfl|rfl) <;>
    exact asSite t.good (calls _ (by decide)) ⟨_,t.scToBytes 0 (by decide)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
