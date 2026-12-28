/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Cyc

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Fin`: W3 of the `N = 1` witness (T6 (3) stage 2)

The boundary pieces of the `N = 1` instance of `CT0T6.ct0V_of_words` at the card's word 0, over
the closed model and the full inventory: the start label `L0` (`CT0T6W3`: the two entry states
`stK true` / `stK false`, which differ in the secret limb bytes), its SEE reset into the decode
label (`hseeX`), progress (`hprogX`: the real LDP cycle, `cycK`), and the boundary step into the
end label `L1` (`hupX`): `EW`'s labelling with the state invariant "after the SEE reset: the core
end facts (`EndCore`) and word 1's S3 hypotheses", from the rebuilt S3 start of word 1
(`ready1K`) and the cycle's register agreement (`next_agree`). Not a CT0 claim.
-/

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rebuildLocs)
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.TwoRun
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness (EW)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- The end label: `EW`'s labelling (register invariant `True`); at the next SEE reset, the core
end facts and word 1's S3 hypotheses. -/
noncomputable def L1 : SLab :=
  ⟨(EW pubX pubMemX).lab, fun t => CT0T6.EndCore (seeReset t) ∧
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
        IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t) c acc⟩

theorem l1_lab : L1.lab = (EW pubX pubMemX).lab := rfl

/-- Both entry states are in `L0`. -/
theorem stK_mem (k : Bool) : L0.sinv (stK k) := ⟨k, rfl⟩

/-- The two entry states differ in a secret byte (`a`'s low limb byte, `0x20008`). -/
theorem secret_differs : secK 0x20008 ∧
    (stK true).mem.get? 0x20008 ≠ (stK false).mem.get? 0x20008 := by
  refine ⟨by unfold secK; omega, ?_⟩
  rw [LtbCt0Witness.limbA_stK, LtbCt0Witness.limbA_stK]
  decide

/-- **W3 `hprog`**: the real LDP cycle at either entry state. -/
theorem hprogX {real : Type} [SailReal real] [SailReal.Laws real] (s : State) (hs : L0.sinv s) :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s t := by
  obtain ⟨k, rfl⟩ := hs
  exact cycK k

section Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts


/-- **W3 `hup`**: after the LDP cycle at either entry state, the end label's invariant. -/
theorem hupX {real : Type} [SailReal real] [SailReal.Laws real] (s t : State) (hs : L0.sinv s)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s t) : L1.sinv t := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨c0, acc, H, -⟩ := ready1K k t hc
  rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0] at H
  have hag : Agree rebuildLocs (seeReset (stK k)).regs (seeReset t).regs := by
    obtain ⟨c, acc', sF, B⟩ :=
      LineCert.start_of_ready I0 hI0 _ _ (siteK k) 0 (stK k) (invK k).2
    exact next_agree B hav0RK hc
  have hic : featureAt (seeReset t).regs .FEAT_PMUv3_ICNTR = false := by
    rw [← IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree hag
      (by simp [rebuildLocs, rLocs, IsaWitness.Std.Cycle.InstrFrame.cfgLocs]),
      LtbCt0Witness.seeReset_stK, LtbCt0Witness.regs_stK]
    decide +kernel
  exact ⟨⟨H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
    H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩, hic, H.nonSecure⟩,
    c0, acc, H⟩

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
