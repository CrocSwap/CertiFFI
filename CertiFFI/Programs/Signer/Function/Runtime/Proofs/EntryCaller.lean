/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscCaller
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2

public section
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscCaller
open CertiFFI.Card.Rules.Release.Export
open CardNoRetry CycleKeepsUserSplitPL CycleKeepsUserSplitPT S3RebuildCfg
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Static inputs to EntryTransfer.after_fetched at the pinned call. This
ties the encoded BL to the image and its relocated target. The predecessor
state, actual fetch and execution remain separate obligations. -/
theorem caller_word :
    isCanonicalCode[35]? = some (word 35).toNat ∧
    isCanonicalCode[34]? ≠ some (word 35).toNat ∧
    Forms.Branch.BL.encode x35 = word 35 ∧
    LineCert.WordStatic (word 35) ∧ NonRaiserWord (word 35) = true ∧
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (rebuildAvoid ++ SvebM1b.btLocs) (word 35) ∧
    (word 35).extractLsb' 12 20 ≠ SvebM1b.eretTop ∧
    ∀ (lb : BitVec 64) (r : Regs),
      Forms.Branch.BL.target x35 r = lb + BitVec.ofNat 64 Facts.lessThanBitOff ↔
      r._PC = lb + isCanonicalOff + 4 * 35 := by
  refine ⟨by decide +kernel, by decide +kernel, enc_35, static_35, by decide +kernel,
    hav_35, by decide +kernel, ?_⟩
  intro lb r
  have atPC : Forms.Branch.BL.target x35 { r with _PC := lb + isCanonicalOff + 4 * 35 } =
      lb + BitVec.ofNat 64 Facts.lessThanBitOff := by
    unfold Forms.Branch.BL.target
    dsimp only
    rw [BitVec.add_assoc lb, BitVec.add_assoc lb]
    exact congrArg (lb + ·) (by decide +kernel)
  rw [← atPC]
  unfold Forms.Branch.BL.target
  dsimp only
  have cancel {a b c : BitVec 64} (h : a + c = b + c) : a = b := by
    simpa only [BitVec.add_sub_cancel] using congrArg (· - c) h
  exact ⟨cancel, fun h => by rw [h]⟩

end CertiFFI.Programs.Signer.Runtime
