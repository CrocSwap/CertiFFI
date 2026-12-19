/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Native
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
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
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open CertiFFI.Card.Rules.Std.UserView.Abi CertiFFI.Card.OS.Standard.V1Join
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open IsaWitness.Std.UserView IsaWitness.Std.Cycle

open CertiFFI.Programs.Signer.Function.Card.LessThanBitClose

/-- The remaining window invariant is stated directly on every model path
from a seal cut. Its kernel indices are raw, before removing environment steps. -/
@[expose] def PathInvariant (g : Setup) (a : Input) (r : LaunchRecord)
    (D : DeploymentConstraints r.os) (img : Image) : Prop :=
  ∀ k s, X g a r k s → ∀ seq ks os kf sf,
    Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s seq ks os kf sf →
    TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
      (addr r Facts.lessThanBitOff) r.base img Facts.sealOff s seq ks

/-- Conditional frame and own-write card on the indexed view of this path.
The body retains the no-block and no-stop guards through first return.
It makes no eventual-return claim. -/
theorem pathCard {g : Setup} {a : Input} {r : LaunchRecord}
    {D : DeploymentConstraints r.os} {img : Image}
    (invariant : PathInvariant g a r D img)
    {k s seq ks os kf sf} (x : X g a r k s)
    (path : Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s seq ks os kf sf) :
    ∃ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v kf sf ∧
      CardLtbV1Body I0 hI0 Words.invNoLs64 r.vvar r.vdso r.fa D r.tidOf r.main
        (SignerFootprint r) (addr r Facts.lessThanBitOff) r.base img Facts.sealOff flow
        (CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0)
        (fun u => CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView u).sp 0)
        (runOf r.vvar r.vdso r.fa r.main s seq kf) k (threadStates seq r.main) v := by
  obtain ⟨len,first,last,finish,b⟩ := modelView (r := r) path
  obtain ⟨v,l,t,view⟩ := b.toView len first
  have hk := Option.some.inj (view.tail.1.symm.trans last)
  have ht := Option.some.inj (view.tail.2.1.symm.trans finish)
  rw [hk,ht] at view
  have body := window (r := r) first view (invariant _ _ x _ _ _ _ _ path)
  exact ⟨v,view,card_viewFrame_closed (vvar := r.vvar) (vdso := r.vdso) (fa := r.fa)
    (D := D) (tidOf := r.tidOf) (main := r.main) (F := SignerFootprint r)
    (addr r Facts.lessThanBitOff) r.base img Facts.sealOff (fun _ h => h.1) _ k _ v view.length body⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
