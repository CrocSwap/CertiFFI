/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPre

/-! SHA constants are read at the address computed by the linked ADRP
and ADD. The pointer depends only on the image base. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks IsaWitness.Forms.Impl.Forms

def tablePtr (base : BitVec 64) :=
  (Setup.out base (Vector.replicate 31 0) 0 none (fun _ => none) Sha.initial).g[16]

theorem relocated (base : BitVec 64) (s : Sha256State) (t : StateSnap) :
    (Setup.out base t.g t.sp t.fl t.V s).g[16] = tablePtr base := by
  simp (disch := decide) [tablePtr,Setup.out,block4_out,
    b4_g_39,b4_g_40,
    b4_g_41,b4_g_42,b4_g_43,b4_g_44,b4_g_45,b4_g_46,b4_g_47,b4_g_48,
    LogicalShift.Orr.operands,Vector.getElem_setIfInBounds_ne]
  simp only [b4_g_38,Vector.getElem_setIfInBounds_self]
  rw [KitL1.addSubImmU_val64 _ _ _ rfl,KitL1.addSubImmU_val64 _ _ _ rfl]
  simp [KitL1.op64U,snapRegs,b4_g_37,AddressRelative.Adrp.operands,KitL1.addrRelU]
  simp only [Vector.getElem_setIfInBounds, show (16 : Fin 31).val = 16 from rfl, ↓reduceIte]

def constants : SHA.View := fun i =>
  if h : i < 64 then (Sha.constants[i]'(by rw [Sha.constants_size]; exact h)).toBitVec else 0

theorem keys : SHA.Table constants := by
  intro i hi
  simp only [constants,dite_eq_left hi]

def table (base : BitVec 64) : Inner.Table := ⟨base,tablePtr base,constants⟩

structure TableAt (c : Inner.Call) (base : BitVec 64) : Prop where
  read : ∀ i, i < 64 → ReadOK c.s₀ c.init.V
    (tablePtr base + BitVec.ofNat 64 (4 * i)) 4 (constants i)
  sep : ∀ i, i < 256 → c.outside (tablePtr base + BitVec.ofNat 64 i)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
