/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Ready
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
/-- Turn the form-specific execution arm into an actual successful cycle. -/
theorem Ready.progress {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : CardNoRetry.NonRaiserWord w = true)
    (arm : FormRunOkAt Rat fullInventory (seeReset s) w) :
    ∃ t, UserCycle Rat fullInventory s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0
    rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code
  exact progress_of_code H B.hcs B.hWR B.hRS r.quiet w
    fw sc arm nr (fun _ _ h => h)

/-- Compose per-form results without losing the intermediate state or changing the log. -/
theorem Steps.prepend {s t u : State} {xs : List State}
    (c : UserCycle Rat fullInventory s t) (tail : Steps t xs u) : Steps s (s :: xs) u :=
  .cons c.1 c.2.2.2 (logged c.1) tail

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
