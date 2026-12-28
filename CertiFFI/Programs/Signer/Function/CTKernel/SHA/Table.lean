/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Invariants

/-! Discharge the data independence of the relocated SHA constants address. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

private theorem address_eq (base : BitVec 64) (t u : StateSnap) (s r : Sha256State) :
    (Setup.out base t.g t.sp t.fl t.V s).g[16] =
    (Setup.out base u.g u.sp u.fl u.V r).g[16] := by
  simp [Setup.out, block4_out, b4_g_48, b4_g_47, b4_g_46, b4_g_45, b4_g_44, b4_g_43,
    b4_g_42, b4_g_41, b4_g_40, b4_g_39, b4_g_38]
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64, IsaWitness.Release.Export.KitL1.op64U, snapRegs,
    b4_g_37, AddressRelative.Adrp.operands, IsaWitness.Release.Export.KitL1.addrRelU]

/-- Evaluate the generated ADRP/ADD result once per image. No relocation
immediates from the unlinked archive are baked into this definition. -/
def tableAddress (base : BitVec 64) : BitVec 64 :=
  (Setup.out base (Vector.replicate 31 0) 0 none (fun _ => none) Sha.initial).g[16]

theorem relocated (base : BitVec 64) (s : Sha256State) (t : StateSnap) :
    (Setup.out base t.g t.sp t.fl t.V s).g[16] = tableAddress base :=
  address_eq base t ⟨Vector.replicate 31 0, 0, none, fun _ => none⟩ s Sha.initial

def constants : View := fun i =>
  if hi : i < 64 then (Sha.constants[i]'(by rw [Sha.constants_size]; exact hi)).toBitVec
  else 0

theorem constants_table : Table constants := by
  intro i hi
  simp [constants, hi]

/-- The linked table need only supply the native little-endian constant words
and a normal low memory range. -/
theorem readConstant {base : BitVec 64} {v : Walk.Bytes} {s₀ : State}
    (bytes : Walk.WordPrefix v (tableAddress base) 64 constants)
    (normal : Normal s₀ (tableAddress base) 256)
    (low : (tableAddress base).toNat + 256 ≤ 2 ^ 55) (i : Nat) (hi : i < 64) :
    ReadOK s₀ v (tableAddress base + BitVec.ofNat 64 (4 * i)) 4 (constants i) := by
  refine ⟨bytes i hi, ?_, ?_⟩
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact normal _ (by omega)
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
end
