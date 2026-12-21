/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyKey
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked

/-! Recover the EC and field bases and check each verify_key call against the linked text. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


open CertiFFI.Card Walk.OpStep Walk.Region Walk.CalleeFrame
open IsaWitness.Forms.Impl.Forms
open Linked Gen

def pointUnit := callOffset (offset innerUnit CtEcdsaVerifyKey.entry 44)
  (CtEcdsaVerifyKey.words 44) - CtEcmultGen.entry

def fieldUnit := callOffset (offset innerUnit CtEcdsaVerifyKey.entry 75)
  (CtEcdsaVerifyKey.words 75) - CtFeToBytes.entry

variable {E : Env} {root : BitVec 64}

theorem asSite {pc dst : BitVec 64} (good : E.Safe)
    (link : ∃ imm, Link E pc dst imm) (entry : ∃ w, E.code dst w) :
    ∃ w imm, BlSite E pc dst w imm := by
  obtain ⟨imm,h⟩ := link
  obtain ⟨w,hw⟩ := entry
  refine ⟨_,imm,h.code,⟨w,hw⟩,h.continues,h.form,rfl,h.safe,?_,h.dest⟩
  have := good.low _ _ hw
  omega

theorem direct {unit entry unit' entry' : BitVec 64} {count : Nat} {words : Nat → BitVec 32}
    (h : mapped E root unit entry count words) (i : Nat) (hi : i < count)
    (ok : callCheck (offset unit entry i) (offset unit' entry' 0) (words i) = true) :
    ∃ imm, Link E (root + unit + entry + BitVec.ofNat 64 (4 * i))
      (root + unit' + entry' + BitVec.ofNat 64 (4 * 0)) imm := by
  have mem : E.code (root + offset unit entry i) (words i) := by
    simpa only [offset,BitVec.add_assoc] using h i hi
  have link := linkAtOffset (base := root) (pc := offset unit entry i)
    (target := offset unit' entry' 0) mem ok
  simpa only [offset,BitVec.add_assoc] using link

theorem mappedCode (t : Linked.Image E root) : Code E (root + innerUnit) := by
  refine ⟨t.good,t.det,⟨?_,fun i hi => ⟨_,t.ecdsaVerifyKey i hi⟩⟩,?_⟩
  · have h : CtEcdsaVerifyKeyBlocks.blockIndices.all
        (fun i => decide (i < CtEcdsaVerifyKey.count)) = true := by decide +kernel
    exact fun i hi => t.ecdsaVerifyKey i (of_decide_eq_true (List.all_eq_true.mp h i hi))
  · intro i hi
    have := t.good.low _ _ (t.ecdsaVerifyKey i hi)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) this

theorem linkedSites (t : Linked.Image E root) (u f : BitVec 64) (sites : List Nat)
    (ok : sites.all (fun i => decide (i < CtEcdsaVerifyKey.count) &&
      callCheck (offset innerUnit CtEcdsaVerifyKey.entry i) (offset u f 0)
        (CtEcdsaVerifyKey.words i)) = true) :
    ∀ i ∈ sites, ∃ imm, Link E (CtEcdsaVerifyKeyBlocks.pcAt (root + innerUnit) i)
      (root + u + f + BitVec.ofNat 64 (4 * 0)) imm := by
  intro i hi
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hi)
  exact direct t.ecdsaVerifyKey i (of_decide_eq_true row.1) row.2

theorem mappedTests (t : Linked.Image E root)
    (high : mapped E root scalarUnit CtScIsHigh.entry CtScIsHigh.count CtScIsHigh.words) :
    Tests E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨t.scIsZero,high,?_,?_⟩
  · have calls := linkedSites t scalarUnit CtScIsZero.entry [14, 22, 31, 90] (by decide +kernel)
    rintro i (rfl|rfl|rfl|rfl) <;>
      exact calls _ (by decide)
  · exact direct (unit' := scalarUnit) (entry' := CtScIsHigh.entry)
      t.ecdsaVerifyKey 35 (by decide) (by decide +kernel)

theorem mappedImports (t : Linked.Image E root) :
    Imports E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨t.scFromBytes,?_⟩
  have calls := linkedSites t scalarUnit CtScFromBytes.entry [10, 19, 28, 41, 78] (by decide +kernel)
  rintro i (rfl|rfl|rfl|rfl|rfl) <;>
    exact asSite t.good (calls _ (by decide)) ⟨_,t.scFromBytes 0 (by decide)⟩

theorem mappedArithmetic (t : Linked.Image E root)
    (inv : Scalar.CtScInv.Code E (root + scalarUnit) (root + scalarUnit) (root + scalarUnit))
    (ret : E.code (CtScInvBlocks.pcAt (root + scalarUnit) 331) retX30Word) :
    Arithmetic E (root + innerUnit) (root + scalarUnit) := by
  refine ⟨inv,ret,?_,?_⟩
  · exact asSite t.good (direct (unit' := scalarUnit) (entry' := CtScInv.entry)
      t.ecdsaVerifyKey 50 (by decide) (by decide +kernel)) (inv.inv.2 0 (by decide))
  · have calls := linkedSites t scalarUnit CtScMul.entry [54, 58] (by decide +kernel)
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
      t.ecdsaVerifyKey 75 (by decide) (by decide +kernel)

def mappedPoints (t : Linked.Image E root) (hp : Secp.CoprimeP) (hf : Secp.FermatP)
    (p : PointImage E (root + pointUnit) (root + fieldUnit)) :
    @Points E (root + innerUnit) (root + pointUnit) (root + fieldUnit) (fpFieldLaw hp) := by
  letI := fpFieldLaw hp
  refine ⟨p,Secp.compat hp,hf,?_,?_,?_,?_⟩
  · have calls := linkedSites t pointUnit CtEcmultGen.entry [44, 61] (by decide +kernel)
    rintro i (rfl|rfl) <;>
      exact calls _ (by decide)
  · have calls := linkedSites t pointUnit CtGejToAffine.entry [47, 72] (by decide +kernel)
    rintro i (rfl|rfl) <;>
      exact calls _ (by decide)
  · exact direct (unit' := pointUnit) (entry' := CtEcmult.entry)
      t.ecdsaVerifyKey 65 (by decide) (by decide +kernel)
  · exact direct (unit' := pointUnit) (entry' := CtGejAdd.entry)
      t.ecdsaVerifyKey 69 (by decide) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
