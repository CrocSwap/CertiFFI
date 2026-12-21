/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptBuffer
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed

/-! Relate the patch sequence to the output buffer and the external frame. -/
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

open SHA.Seed (Segment)
open Scalar.CtScToBytes (patchBytes32)

private theorem at32 (w : Walk.Bytes) (p : BitVec 64) (x : Octets) (i : Fin 32) :
    patchBytes32 w p x (p + BitVec.ofNat 64 i.val) = some (byte (pack x) i).toBitVec := by
  rw [packByte]
  unfold patchBytes32 Walk.patch
  rw [show p + BitVec.ofNat 64 i.val - p = BitVec.ofNat 64 i.val by bv_omega]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),ite_eq_left i.isLt]
  simp [i.isLt]

private theorem away {w : Walk.Bytes} {p q : BitVec 64} (x : Octets) (off : Nat)
    (h : off + 32 ≤ (q-p).toNat) :
    patchBytes32 w (p + BitVec.ofNat 64 off) x q = w q := by
  unfold patchBytes32 Walk.patch
  apply ite_eq_right
  rw [show q - (p + BitVec.ofNat 64 off) = (q-p) - BitVec.ofNat 64 off by bv_omega,
    BitVec.toNat_sub,BitVec.toNat_ofNat]
  have := (q-p).isLt
  omega

private theorem before {w : Walk.Bytes} {p : BitVec 64} (x : Octets) (i : Fin 32) :
    patchBytes32 w (p + 33#64) x (p + 1#64 + BitVec.ofNat 64 i.val) =
      w (p + 1#64 + BitVec.ofNat 64 i.val) := by
  unfold patchBytes32 Walk.patch
  apply ite_eq_right
  rw [show p + 1#64 + BitVec.ofNat 64 i.val - (p + 33#64) =
      BitVec.ofNat 64 i.val - 32#64 by bv_omega,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have := i.isLt
  rw [BitVec.toNat_ofNat]
  omega

private theorem offByte {w : Walk.Bytes} {p q : BitVec 64} {b : BitVec 8}
    (h : q ≠ p) : writeByte w p b q = w q := by
  unfold writeByte Walk.patch
  apply ite_eq_right
  change ¬(q-p).toNat < 1
  bv_omega

private theorem tagRead (h : Frame s v t)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (b : BitVec 8) (r x : Limbs4) :
    slots t.V t.sp v.g[0] b r x v.g[0] = some b := by
  have dst := sep 0 (by decide)
  simp only [BitVec.add_zero] at dst
  unfold slots
  rw [h.sp,V.offPut x (V.outside dst 232 32 (by decide)),V.offPut r (V.outside dst 264 32 (by decide))]
  simp [writeByte,Walk.patch]

theorem written (h : Frame s v t)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (b : BitVec 8) (r x : Limbs4) (z : BitVec 8) :
    SHA.Buffer (writeByte (serialized (slots t.V t.sp v.g[0] b r x) v.g[0] r x)
      (v.g[0] + 65#64) z) v.g[0] (packet b (scToBytes r) (scToBytes x) z) := by
  apply packetBuffer
  · rw [offByte (by bv_omega)]
    unfold serialized patchBytes32 Walk.patch
    rw [ite_eq_right (by bv_omega),ite_eq_right (by bv_omega)]
    exact tagRead h sep b r x
  · intro i
    have := i.isLt
    rw [offByte (by bv_omega)]
    unfold serialized
    rw [before]
    exact at32 _ _ _ i
  · intro i
    have := i.isLt
    rw [offByte (by bv_omega)]
    exact at32 _ _ _ i
  · simp [writeByte,Walk.patch]

theorem external (h : Frame s v t) (y : BitVec 32) (r x : Limbs4)
    (q : BitVec 64) (out : beyond v.sp q) (dst : 66 ≤ (q-v.g[0]).toNat) :
    outputMem v t y r x q = v.V q := by
  unfold outputMem
  rw [offByte (by bv_omega)]
  unfold serialized
  rw [away _ 33 (by omega),away _ 1 (by omega)]
  unfold slots
  rw [h.sp,V.offPut _ (V.outside out 232 32 (by decide)),V.offPut _ (V.outside out 264 32 (by decide)),
    offByte (by bv_omega),h.frame q out]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
