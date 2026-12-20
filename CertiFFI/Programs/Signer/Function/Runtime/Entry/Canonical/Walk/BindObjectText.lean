/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Cut
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.FreeObjText
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.TraceImage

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
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (codeBytes)

theorem objImage (image : ImageAt r s) :
    Step.CodeImg (seeReset s) (r.base + FreeObj.foEntry) FreeObj.foLen FreeObj.foImg := by
  apply cutText (start := FreeObj.foEntry.toNat - Facts.load1Vaddr) image rfl (by decide)
  refine joinExtract (m := 64) (n := 52) (extractEq freeObject0 (by decide +kernel)) ?_
  exact extractEq freeObject64 (by decide +kernel)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
