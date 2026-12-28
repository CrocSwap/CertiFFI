/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.Limbs4
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Bridge the scalar output limb layout to the stack representation used by initialization. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


namespace ScalarView
open CertiFFI.Math.Limbs4

theorem joinNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x +++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem bits (a : Limbs4) :
    BitVec.ofNat 256 a.val = (a.d3 +++ a.d2) +++ (a.d1 +++ a.d0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.val_lt,joinNat,joinNat,joinNat]
  unfold Limbs4.val
  omega

def store (V : Walk.Bytes) (p : BitVec 64) (a : Limbs4) : Walk.Bytes :=
  Walk.patch (Walk.patch V p 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a.d0 a.d1).extractLsb' (8 * j) 8))
    (p + 16#64) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a.d2 a.d3).extractLsb' (8 * j) 8)

theorem same (V : Walk.Bytes) (p : BitVec 64) (a : Limbs4) (q : BitVec 64)
    (far : 32 ≤ (q - p).toNat) : store V p a q = V q := by
  have sep : 16 ≤ (q - (p + 16#64)).toNat := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  unfold store Walk.patch
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem scalarAt (V : Walk.Bytes) (p : BitVec 64) (a : Limbs4) : ScalarAt (store V p a) p a.val := by
  intro i hi
  have off : (p + BitVec.ofNat 64 i - p).toNat = i := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  unfold store Walk.patch
  rw [bits]
  by_cases lo : i < 16
  · have sep : 16 ≤ (p + BitVec.ofNat 64 i - (p + 16#64)).toNat := by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right (by omega),off,ite_eq_left lo,BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    rfl
  · have pos : (p + BitVec.ofNat 64 i - (p + 16#64)).toNat = i - 16 := by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    rw [pos,ite_eq_left (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
      show 8 * i - (64 + 64) = 8 * (i - 16) by omega]
    rfl

def bytes (v : Vector (BitVec 8) 32) : Bytes 32 := Sha.buffer 32 (fun i => ⟨v[i.val]⟩)

theorem octets (v : Vector (BitVec 8) 32) : Reduction.octets (bytes v) = v := by
  ext i hi
  simp only [Reduction.octets,Vector.getElem_ofFn,bytes,byte,Sha.buffer_get]

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
