/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Rounds
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! Round initialization in the generated compression block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Setup
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (s : Sha256State)

attribute [local simp] block4_out
  b4_g_33 b4_g_34 b4_g_35 b4_g_36 b4_g_37 b4_g_38 b4_g_39 b4_g_40
  b4_g_41 b4_g_42 b4_g_43 b4_g_44 b4_g_45 b4_g_46 b4_g_47 b4_g_48
  LogicalShift.Orr.operands AddressRelative.Adrp.operands

def out :=
  let x := lanes s
  block4_out base g sp fl V x.a x.b x.c x.d x.e x.f x.g x.h

theorem loaded :
    Rounds.active (out base g sp fl V s).g = lanes s ∧
    Rounds.saved (out base g sp fl V s).g = lanes s := by
  simp (disch := decide) [out, Rounds.active, Rounds.saved, mov, read,
    show ∀ x : Word, low (Sail.BitVec.zeroExtend x 64) = x from low_widen]

/-- The table pointer is the actual output of the relocation-bearing block.
Its contents and readability are obligations at the linked image. -/
theorem start (msg : Bytes 64) (words : Stack V sp msg 64) :
    let t := out base g sp fl V s
    Rounds.Progress s msg t.g[16] 0 t := by
  dsimp only
  obtain ⟨act,initial⟩ := loaded base g sp fl V s
  refine ⟨act.symm ▸ start_rounds s msg, initial, ?_, ?_, ?_, words⟩
  · exact (BitVec.add_zero _).symm
  · simp [out]
    rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
    exact BitVec.add_zero _
  · have init (r : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,64,18⟩ r = 64#64 := by
      change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,64,18⟩ (Vector.replicate 31 0) = _
      decide +kernel
    simp [out]
    exact init _

theorem untouched (i : Fin 31) (hi : i.val = 0 ∨ 24 ≤ i.val) :
    (out base g sp fl V s).g[i.val] = g[i.val] := by
  simp (disch := omega) [out, Vector.getElem_setIfInBounds_ne]

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

theorem access (E : Env) (s₀ : State) (buf : Buffer V g[0] (Sha.nativeState s))
    (normal : ∀ j, j < 32 → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
      (seeReset s₀) (g[0] + BitVec.ofNat 64 j))
    (bound : g[0].toNat + 32 ≤ 2 ^ 55) :
    let x := lanes s
    Block4Ok E s₀ base g sp fl V x.a x.b x.c x.d x.e x.f x.g x.h := by
  have pair (i : Nat) (hi : i+1 < 8) :
      ReadOK s₀ V (g[0] + BitVec.ofNat 64 (4 * i)) 8
        (Walk.Pair32.pair8 (stateView s i) (stateView s (i+1))) := by
    refine ⟨load_state buf i hi, ?_, ?_⟩
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact normal _ (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  constructor <;> simp (disch := decide) [baseOf, read64]
  · exact pair 0 (by decide)
  · exact pair 2 (by decide)
  · exact pair 4 (by decide)
  · exact pair 6 (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Setup
end
