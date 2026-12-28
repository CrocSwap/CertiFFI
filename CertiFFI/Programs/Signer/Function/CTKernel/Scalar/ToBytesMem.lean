/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ToBytesSelect
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! Track every stored octet independently of store order. -/
open IsaWitness.Release.Export.Walk.WordResult (shiftRight)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
open CertiFFI.Math.Limbs4 Scalar.Math SimStep CondSubN SnapEval
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Rules.Release.Export
open Gen.CtScToBytesBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (t : Limbs4)


open IsaWitness.Forms.Impl
open Walk.WordResult

def patchBytes32 (v : Walk.Bytes) (p : BitVec 64) (b : Vector (BitVec 8) 32) : Walk.Bytes :=
  Walk.patch v p 32 (fun i => b[i]?.getD 0)

structure Placed (v : Walk.Bytes) (p : BitVec 64) (b : Vector (BitVec 8) 32)
    (w : Walk.Bytes) (js : List Nat) : Prop where
  hit : ∀ i : Fin 32, i.val ∈ js → w (p + BitVec.ofNat 64 i.val) = some b[i.val]
  far : ∀ q, 32 ≤ (q-p).toNat → w q = v q

variable {v w : Walk.Bytes} {p : BitVec 64} {b : Vector (BitVec 8) 32} {js : List Nat}

theorem start : Placed v p b v [] := ⟨by simp,fun _ _ => rfl⟩

theorem finish (h : Placed v p b w js) (all : ∀ i : Fin 32, i.val ∈ js) :
    w = patchBytes32 v p b := by
  funext q
  unfold patchBytes32 Walk.patch
  split
  · rename_i hi
    simp only [Vector.getElem?_eq_getElem hi,Option.getD_some]
    have read := h.hit ⟨_,hi⟩ (all _)
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at read
    rw [show p + (q-p) = q by bv_omega] at read
    exact read
  · exact h.far q (by omega)

theorem put (h : Placed v p b w js) {o : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
    (i : Nat) (hi : i < 32) (size : n = 1) (addr : o = p + BitVec.ofNat 64 i)
    (value : f 0 = b[i]) :
    Placed v p b (Walk.patch w o n f) (i :: js) := by
  subst n o
  constructor
  · intro j mem
    unfold Walk.patch
    simp only [List.mem_cons] at mem
    rcases mem with eq|mem
    · subst i
      simp [value]
    · split
      · rename_i hit
        have eq : i = j.val := by
          simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hit
          omega
        subst i
        simp [value]
      · exact h.hit j mem
  · intro q far
    have sep : ¬(q - (p + BitVec.ofNat 64 i)).toNat < 1 := by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
      omega
    unfold Walk.patch
    rw [ite_eq_right sep,h.far q far]

theorem byteStore (r : BitVec 5) (h : r.toNat < 31) :
    (Sail.BitVec.castWidth (m := 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8*0) 8 =
      g[r.toNat].extractLsb' 0 8 := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,IsaWitness.Release.Export.KitL1.onGpr,Nat.ne_of_lt h,h,Sail.BitVec.castWidth]
  <;> rfl

theorem right (x : MaskImmediate.Fields) (wm tm : BitVec 64) (lr : x.Rn.toNat < 31)
    (mask : tm = IsaWitness.Release.Export.KitL1.lowMask64 (64 - x.immr.toNat)) (part : wm &&& tm = tm) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true x wm tm g = g[x.Rn.toNat] >>> x.immr.toNat := by
  rw [shiftRight g x wm tm x.Rn _ rfl x.immr.isLt rfl mask part,read64 _ _ lr]

theorem emit {g : Vector (BitVec 64) 31} {sp : BitVec 64} {o : BitVec 12} {r : BitVec 5}
    (h : Placed v p b w js) (hi : o.toNat < 32) (hr : r.toNat < 31)
    (addr : g[0] = p) (value : g[r.toNat].extractLsb' 0 8 = b[o.toNat]) :
    Placed v p b (Walk.patch w (baseOf g sp 0#5 + LoadStore.StrbImmU.offset ⟨o,0,r⟩)
      1 (fun j => (Sail.BitVec.castWidth (m := 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8*j) 8))
      (o.toNat :: js) := by
  refine put h _ hi rfl ?_ ((byteStore g r hr).trans value)
  rw [← addr]
  rfl


end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
