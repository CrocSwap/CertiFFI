/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Close

/-! # `LessThanBit.CT0WLdpPairWitness`: the word-0 `LDP` start label on CT0's witness pair (D2049)

`ct0_ldp_premises_witness`: the start label of word 0 (`LDP x8, x11, [x1, #8]`),
`ltbSL 0x80 0 0x40 secK r0K 0 x0w`, holds on CT0's real witness pair `(stK true, stK false)`.
So `CT0WLdpClose.o9bL_0c`'s precondition is met at a real pair, and its `SPairM` is not vacuous.

Proof: `CT0Run.ct0C_nonvacuous` gives `SLow (ltbLab 0)` on the pair and `CardEntryC` at both
states, which is `SLow (ltbM 0)` (`ltbM 0`'s state invariant is `LtbScope 0 ∧ CardEntryC`).
`CT0WLdpWitness.ltbSL_of_entry` (through `o3c`) and `ldp_rows_stK` (`ReadyCfg`, `LdpReadFacts`)
then give `SLow (ltbSL 0 x0w) (seeReset (stK true)) (seeReset (stK false))`. `seeReset_stK`
(cited through the `CT0WitnessFacts` bundle)
(`SEE` is already `-1` at `stK`) rewrites the two state arguments, `seeReset (stK k)`, to `stK k`:
the label is taken at word 0's actual step-start state.

`ct0_ldp_premises_witness'`: the same, closed at `SveV1Closed` (`I0`, `hI0`, every model fact
class by its exported closed value; `real := Rat`), as `CT0Close.ct0C_nonvacuous'`. No
hypotheses.

Word 0 only: the start labels of words 1, 12 and 15 are reached through the CT0 chain, covered by
the chain's own witness. No per-word witness is claimed for them.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpPairWitness
set_option autoImplicit false

section ImageParams
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts]
  [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.ModelIface.Step.StepFacts]

include I hI in
/-- **D2049**: word 0's `LDP` start label on CT0's witness pair. -/
theorem ct0_ldp_premises_witness (real : Type) [SailReal real] [SailReal.Laws real] :
    SLow (ltbSL 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0 x0w) (stK true) (stK false) := by
  obtain ⟨hs, hE, hE2, -⟩ := CT0Run.ct0C_nonvacuous I hI (real := real)
  have hM : SLow (ltbM I hI (real := real) 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0)
      (stK true) (stK false) := by
    exact ⟨hs.1, by simp only [ltbM, ↓reduceIte]; exact ⟨hs.2.1, hE⟩,
      by simp only [ltbM, ↓reduceIte]; exact ⟨hs.2.2, hE2⟩⟩
  have h := CT0WLdpWitness.ltbSL_of_entry I hI (real := real) _ _ _ _ _ hM
    (CT0WLdpWitness.ldp_rows_stK true).1 (CT0WLdpWitness.ldp_rows_stK false).1
    (CT0WLdpWitness.ldp_rows_stK true).2 (CT0WLdpWitness.ldp_rows_stK false).2
  have e := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts.ct0_witness_facts.2.1
  rwa [e true, e false] at h
end ImageParams

section Closed
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- **D2049, closed**: `ct0_ldp_premises_witness` at `SveV1Closed`, `real := Rat`. -/
theorem ct0_ldp_premises_witness' :
    SLow (ltbSL 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0 x0w) (stK true) (stK false) :=
  ct0_ldp_premises_witness IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 Rat

end Closed

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpPairWitness
