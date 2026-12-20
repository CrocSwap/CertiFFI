/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Cut
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.ModulusData

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open Seal.ProgramWitness
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le)

theorem modulusByte (image : ImageAt r s) (i : Nat) (hi : i < 40) :
    userMem s (Seal.addr r Facts.dataSlot.value + BitVec.ofNat 64 i) = some (bytes_modData0 i) := by
  have bound : Facts.dataSlot.value + 40 ≤ Facts.load0Filesz := by decide
  obtain ⟨b,hb,h⟩ := image.readOnly (Facts.dataSlot.value + i) (by omega)
  have chk : fileByte SignerImage.seg0 (Facts.dataSlot.value + i) = bytes_modData0 i :=
    modData0 i hi
  unfold fileByte at chk
  rw [hb] at chk
  change b = _ at chk
  rw [← chk,← h]
  unfold Seal.addr
  rw [show Facts.load0Vaddr = 0 by decide,Nat.zero_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem modulusData (image : ImageAt r s) :
    BytesAt (userMem s) (Seal.addr r Facts.dataSlot.value + 8#64) scalarModulus.w0.toBitVec ∧
    BytesAt (userMem s) (Seal.addr r Facts.dataSlot.value + 16#64) scalarModulus.w1.toBitVec ∧
    BytesAt (userMem s) (Seal.addr r Facts.dataSlot.value + 24#64) scalarModulus.w2.toBitVec ∧
    BytesAt (userMem s) (Seal.addr r Facts.dataSlot.value + 32#64) scalarModulus.w3.toBitVec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have chk : ∀ k : Fin 8, bytes_modData0 (8 + k.val) = le scalarModulus.w0.toBitVec k.val := by decide +kernel
    rw [BitVec.add_assoc,← BitVec.ofNat_add,modulusByte image _ (by omega),chk ⟨j,hj⟩]
  · intro j hj
    have chk : ∀ k : Fin 8, bytes_modData0 (16 + k.val) = le scalarModulus.w1.toBitVec k.val := by decide +kernel
    rw [BitVec.add_assoc,← BitVec.ofNat_add,modulusByte image _ (by omega),chk ⟨j,hj⟩]
  · intro j hj
    have chk : ∀ k : Fin 8, bytes_modData0 (24 + k.val) = le scalarModulus.w2.toBitVec k.val := by decide +kernel
    rw [BitVec.add_assoc,← BitVec.ofNat_add,modulusByte image _ (by omega),chk ⟨j,hj⟩]
  · intro j hj
    have chk : ∀ k : Fin 8, bytes_modData0 (32 + k.val) = le scalarModulus.w3.toBitVec k.val := by decide +kernel
    rw [BitVec.add_assoc,← BitVec.ofNat_add,modulusByte image _ (by omega),chk ⟨j,hj⟩]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
