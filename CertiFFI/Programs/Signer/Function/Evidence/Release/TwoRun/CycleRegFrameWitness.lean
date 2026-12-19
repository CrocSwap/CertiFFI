/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
public import CertiFFI.Card.Bridge.Release.TwoRun.FetchReadySame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready

/-!
# `Release.TwoRun.CycleRegFrameWitness`: the T6 frames at the CT0 witness state (D2049)

* `bookKeep_witness`: at `stK k`, the prefix's real `pipeReg` write is a `BookKeep` step from a
  state with `Debug.Off` and `UserCtx`, and both hold after it (`FpKeep.debugOff`,
  `FpKeep.userCtx` at `bookFp`).
* `fetchReadySame_witness`: `FetchReady` at `stK k`, at a state with the same registers and
  memory and a different choice occurrence count (`bumpState`), and after it
  (`fetchReady_same_regs_mem`).
-/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrameWitness
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false
set_option maxRecDepth 30000

variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]

private theorem bookKeep_at (s : State) (ho : Debug.Off s) (hu : Debug.UserCtx s) :
    BookKeep s (setReg pipeReg () s) ∧ Debug.Off s ∧ Debug.UserCtx s ∧
      Debug.Off (setReg pipeReg () s) ∧ Debug.UserCtx (setReg pipeReg () s) :=
  have h := bookKeep_pipeReg s
  ⟨h, ho, hu, h.debugOff (hoff := ho), h.userCtx (hu := hu)⟩

theorem bookKeep_witness (k : Bool) :
    BookKeep (stK k) (setReg pipeReg () (stK k)) ∧ Debug.Off (stK k) ∧ Debug.UserCtx (stK k) ∧
      Debug.Off (setReg pipeReg () (stK k)) ∧ Debug.UserCtx (setReg pipeReg () (stK k)) :=
  bookKeep_at (stK k) (off k) (user k)

private theorem bump_ne (s : State) :
    (bumpState 769 s).choiceOcc.getD 769 0 ≠ s.choiceOcc.getD 769 0 := by
  simp [bumpState]

private theorem fetchReadySame_at (s : State) (h : FetchReady (fun _ => True) s) :
    FetchReady (fun _ => True) s ∧ (bumpState 769 s).regs = s.regs ∧
      (bumpState 769 s).mem = s.mem ∧
      (bumpState 769 s).choiceOcc.getD 769 0 ≠ s.choiceOcc.getD 769 0 ∧
      FetchReady (fun _ => True) (bumpState 769 s) :=
  ⟨h, rfl, rfl, bump_ne s, FetchReadySame.fetchReady_same_regs_mem h rfl rfl⟩

theorem fetchReadySame_witness (k : Bool) :
    FetchReady (fun _ => True) (stK k) ∧ (bumpState 769 (stK k)).regs = (stK k).regs ∧
      (bumpState 769 (stK k)).mem = (stK k).mem ∧
      (bumpState 769 (stK k)).choiceOcc.getD 769 0 ≠ (stK k).choiceOcc.getD 769 0 ∧
      FetchReady (fun _ => True) (bumpState 769 (stK k)) :=
  fetchReadySame_at (stK k)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK k (fun _ => True) (fun _ _ => trivial))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrameWitness
