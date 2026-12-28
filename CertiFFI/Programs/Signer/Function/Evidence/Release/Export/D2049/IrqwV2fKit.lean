/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Routes
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Rules.Release.Export.CardFetchAbort
public import CertiFFI.Card.Rules.Release.Export.CardFetchAbortEsr
public import CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Bridge.Cycle.Export.S3
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSyncEnd
/-!
# `Release.Export.D2049.IrqwV2fKit`: D2049 witnesses for the D2376 V2f fetch-abort rows

`CardFetchAbort.el_ne0_fetchAbort` and `UserFetchFaultAt.fetchFault_at` are met at
`LtbFaultWitness.stF`: `stC` with its PC at VA `0x1000`, whose level-3 entry is invalid inside the
mapped chain (`fault0`: every alternative is a level-3 translation fault, no residual). The S3 start
set is the L1 premise groups at `stF` (`chip`, `maintained`, the run premises with `tr := .fault`;
the word premises hold because no alternative is ok). `WitnessedRetry` holds for the same reason;
`S3RunScope` holds because no run from `stF` reaches `__DecodeExecute` (its fetch faults,
`fetchFault_at`). The cycle and its level above EL0 are S3's own classification
(`Export.S3.s3Classified`): every alternative faults, so the cycle ends in an exception entry.
-/
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness (stF)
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
  arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1
  arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved
  arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0
  arch_Fetch_Receipt_Lo32_Open

private theorem ne0 {t : State} {el : BitVec 2} (h : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (ht : t.regs.PSTATE.EL = el) : t.regs.PSTATE.EL ≠ 0#2 := by
  rcases h with rfl | rfl | rfl <;> rw [ht] <;> decide

/-- The interrupt poll at `stF` (one kernel evaluation): nothing is pending, the poll returns
`false`. -/
private def pollChk : Bool :=
  match cycleDraws stF with
  | .ok r s => (match TakePendingInterrupts r s with
      | .ok false _ => true
      | _ => false)
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pollChk_ok : pollChk = true := by decide +kernel

private theorem poll : ∃ req s1, cycleDraws stF = .ok req stF ∧
    TakePendingInterrupts req stF = .ok false s1 := by
  have h := pollChk_ok
  unfold pollChk at h
  split at h
  · rename_i r s hd
    have hs := IsaWitness.Std.UserView.cycleDraws_state hd
    subst hs
    split at h
    · rename_i s1 ht
      exact ⟨r, s1, hd, ht⟩
    · cases h
  · cases h

/-- **The faulting start set at `stF`**: S3's hypotheses and scopes at a 4-aligned PC whose every
translation alternative faults, and the real cycle from `stF`, which ends above EL0. -/
theorem faultBundle (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory stF c acc ∧
      CfgScope stF ∧ WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory stF c acc ∧
      S3RunScope real @LandScopeQ357S IsaWitness.Release.Export.FormInventory.fullInventory stF ∧
      stF.regs._PC.toNat % 4 = 0 ∧
      (∃ k lvl, ∀ alt ∈ (translate c (memOf stF) (accessOf acc true) stF.regs._PC).alts,
        alt.outcome = .fault k lvl) ∧
      (∃ s4 drawn, ReachFetch stF s4 drawn) ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) stF = .ok () t ∧
        t.regs.PSTATE.EL ≠ 0#2 := by
  open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness in
  obtain ⟨c, acc, hacc, hIn, hall, hres⟩ := fault0
  have noOk : ∀ alt ∈ (translate c (memOf stF) (accessOf acc true) stF.regs._PC).alts,
      ∀ pa a g p, alt.outcome ≠ .ok pa a g p := by
    intro alt h pa a g p e
    rw [hall alt h] at e
    cases e
  have word : WordPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory stF c acc :=
    ⟨⟨fun alt h pa a g p e => absurd e (noOk alt h pa a g p),
      fun alt h pa a g p e => absurd e (noOk alt h pa a g p),
      fun alt h pa a g p e => absurd e (noOk alt h pa a g p),
      fun alt h pa a g p e => absurd e (noOk alt h pa a g p),
      fun alt h pa a g p e => absurd e (noOk alt h pa a g p),
      fun hl => absurd hl (by decide +kernel), fun _ _ h => h⟩,
     fun alt h pa a g p e => absurd e (noOk alt h pa a g p)⟩
  have run : RunPremises stF c acc :=
    ⟨el, nRW, by decide +kernel, by decide +kernel, hacc,
      .fault .translation 3 hIn memOk hall, hres, bttNotReset, il⟩
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory stF c acc :=
    ⟨chip, maintained, word, run⟩
  have H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      IsaWitness.Release.Export.FormInventory.fullInventory stF c acc := by
    rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full]
    exact OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hall' : ∃ k lvl, ∀ alt ∈ (translate c (memOf stF) (accessOf acc true) stF.regs._PC).alts,
      alt.outcome = .fault k lvl := ⟨.translation, 3, hall⟩
  have noExec : ∀ sF sX drawn w, ¬ ReachExec stF sF sX drawn w := by
    rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
    obtain ⟨_, hbad, -⟩ :=
      IsaWitness.Release.Export.FetchFaultAt.fetchFault_at H hRF aligned hall'
    rw [hbad] at hF; cases hF
  have wr : WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory stF c acc :=
    fun alt h pa a g p e => absurd e (noOk alt h pa a g p)
  have hS : S3RunScope real @LandScopeQ357S IsaWitness.Release.Export.FormInventory.fullInventory stF :=
    fun sF sX _ drawn w _ _ hx _ => absurd hx (noExec sF sX drawn w)
  obtain ⟨-, t, hrun, -, hexc, -⟩ :=
    IsaWitness.Export.S3.s3Classified (IsaWitness.Forms.Export.Inventory.canon I0 hI0) real
      IsaWitness.Release.Export.FormInventory.fullInventory stF c acc H cfgScope wr hS
  obtain ⟨cls, hce, -⟩ := hexc hall'
  have hel : t.regs.PSTATE.EL ≠ 0#2 := by
    rcases hce with ⟨-, el, rec, ret, off, hel, -, ht, -⟩ | hs
    · exact ne0 hel ht
    · cases hs with
      | fetch _ s4 tE drawn _ _ hout hend =>
        obtain ⟨el, rec, ret, off, hel, -, ht, -⟩ := hout
        rw [hend.2.1.elPreserved]
        exact ne0 hel ht
      | taken _ sF sX _ _ drawn w _ _ hexec _ _ _ _ => exact absurd hexec (noExec sF sX drawn w)
      | undefined sF sX _ _ drawn w _ _ _ hexec _ _ _ _ _ =>
        exact absurd hexec (noExec sF sX drawn w)
  have hreach : ∃ s4 drawn, ReachFetch stF s4 drawn := by
    obtain ⟨req, s1, hd, htpi⟩ := poll
    have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts
        (IsaWitness.Forms.Export.Inventory.canon I0 hI0) := inferInstance
    obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ :=
      facts.s3_partPrefix IsaWitness.Release.Export.FormInventory.fullInventory stF c acc H req stF s1
        hd htpi
    exact ⟨s4, drawn, ⟨req, stF, s1, s2, s3, hd, htpi, hreset, hpre, hfa⟩⟩
  exact ⟨c, acc, H, cfgScope, wr, hS, aligned, hall', hreach, t, hrun, hel⟩

/-- D2049 joint witness of `CardFetchAbort.el_ne0_fetchAbort`: the faulting fetch at `stF`
(VA `0x1000`, invalid level-3 entry), whose real cycle ends above EL0. -/
theorem w_el_ne0_fetchAbort :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI))
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts
    (And IsaWitness.ModelIface.Arch.UserEntryFlags.Facts
    (And IsaWitness.ModelIface.Step.UserSyncEnd.Facts
    (    Exists fun {inv : InventoryWitnesses} => Exists fun {u : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u
        c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.S3RunScope real (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S)
        inv u)
    (And (u.regs._PC.toNat % 4 = 0)
    (And (Exists fun k => Exists fun lvl => ∀ alt ∈ (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf u) (IsaWitness.Std.Translate.accessOf acc true)
      u.regs._PC).alts, alt.outcome = IsaWitness.Std.Translate.Outcome.fault k lvl)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
      real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s'))
      (Ne s'.regs.PSTATE.EL (BitVec.ofNat 2 0))))))))))))))))))))))))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hal, hall, -, t, hrun, hel⟩ := faultBundle real
  exact ⟨_, _, I0, hI0, missingSysValid, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, s3V2Top_Facts,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, c, acc, H, hcs, wr, hS, hal, hall, t, hrun, hel⟩

/-- D2049 joint witness of `UserFetchFaultAt.fetchFault_at`: the real pre-fetch run from `stF`
(nothing pending, the poll returns `false`) and its faulting fetch. -/
theorem w_fetchFault_at :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (Exists fun {canon : InventoryWitnesses} =>
    Exists fun {inv : InventoryWitnesses} =>
    Exists fun {s : IsaWitness.Std.State} => Exists fun {s4 : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    Exists fun {drawn : __InstrEnc × BitVec 32} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc)
    (And (IsaWitness.Std.Cycle.ReachFetch s s4 drawn)
    (And (s.regs._PC.toNat % 4 = 0) (Exists fun k => Exists fun lvl => ∀ alt ∈
        (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf s) (IsaWitness.Std.Translate.accessOf acc true)
      s.regs._PC).alts, alt.outcome = IsaWitness.Std.Translate.Outcome.fault k
          lvl))))))))))))))))))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  obtain ⟨c, acc, H, -, -, -, hal, hall, ⟨s4, drawn, hreach⟩, -⟩ := @faultBundle Rat _
    IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
      _, _, s4, c, acc, drawn, H, hreach, hal, hall⟩

/-- `stF`'s end-of-instruction latch is A64 (not T16). -/
private theorem encF : stF.regs.«__ThisInstrEnc» ≠ .__T16 := by
  intro h
  have hc : (match stF.regs.«__ThisInstrEnc» with
      | .__T16 => true
      | _ => false) = true := by rw [h]
  revert hc
  decide +kernel

/-- D2049 joint witness of `CardFetchAbortEsr.fetchAbort_ec`: the faulting fetch from `stF`
(`fetchFault_at`'s entry). -/
theorem w_fetchAbort_ec :
    And IsaWitness.ModelIface.ModelFacts.ForArch
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (Exists fun {canon : InventoryWitnesses} => Exists fun {inv : InventoryWitnesses} =>
    Exists fun {s : IsaWitness.Std.State} => Exists fun {s4 : IsaWitness.Std.State} =>
    Exists fun {tE : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg} =>
    Exists fun {acc : AccessDescriptor} => Exists fun {drawn : ArmFull.__InstrEnc × BitVec 32} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypG canon inv s c acc)
    (And (IsaWitness.Std.Cycle.ReachFetch s s4 drawn)
    (And (Ne s.regs.«__ThisInstrEnc» ArmFull.__InstrEnc.__T16)
    (IsaWitness.Std.Cycle.ExceptionOutcomeFrom IsaWitness.Std.Cycle.fetchEntryFp
      IsaWitness.Std.Cycle.ExceptionClass.instrAbort s4 tE))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  obtain ⟨c, acc, H, -, -, -, hal, hall, ⟨s4, drawn, hreach⟩, -⟩ := @faultBundle Rat _
    IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨tE, -, hout, -⟩ :=
    IsaWitness.Release.Export.FetchFaultAt.fetchFault_at H hreach hal hall
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, s4, tE, c, acc,
    drawn, H.toS3HypG, hreach, encF, hout⟩

/-- D2049 joint witness of `CardFetchAbortEsr.el_ne0_fetchAbort_ec`: the faulting cycle from
`stF` (as `w_el_ne0_fetchAbort`), whose latch is A64. -/
theorem w_el_ne0_fetchAbort_ec :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI))
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts
    (And IsaWitness.ModelIface.Arch.UserEntryFlags.Facts
    (And IsaWitness.ModelIface.Step.UserSyncEnd.Facts
    (    Exists fun {inv : InventoryWitnesses} => Exists fun {u : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    And IsaWitness.ModelIface.Step.StepFacts (
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u
        c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.S3RunScope real (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S)
        inv u)
    (And (u.regs._PC.toNat % 4 = 0)
    (And (Exists fun k => Exists fun lvl => ∀ alt ∈ (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf u) (IsaWitness.Std.Translate.accessOf acc true)
      u.regs._PC).alts, alt.outcome = IsaWitness.Std.Translate.Outcome.fault k lvl)
    (And (Ne u.regs.«__ThisInstrEnc» ArmFull.__InstrEnc.__T16)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
      real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s'))
      (Ne s'.regs.PSTATE.EL (BitVec.ofNat 2 0)))))))))))))))))))))))))))))))))))))))))
    := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hal, hall, -, t, hrun, hel⟩ := faultBundle real
  refine ⟨_, _, I0, hI0, missingSysValid, inferInstance, ?_⟩
  repeat (first | refine ⟨s3V2Top_Facts, ?_⟩ | refine ⟨inferInstance, ?_⟩)
  exact ⟨_, _, c, acc, inferInstance, H, hcs, wr, hS, hal,
    hall, encF, t, hrun, hel⟩

/-- D2049 joint witness of `CardFetchAbortExit.el_ne0_fetchAbort_exit`: the faulting cycle from
`stF` (as `w_el_ne0_fetchAbort`), every carrier. -/
theorem w_el_ne0_fetchAbort_exit :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI))
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
    (And IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts
    (And IsaWitness.ModelIface.Arch.UserEntryFlags.Facts
    (And IsaWitness.ModelIface.Step.UserSyncEnd.Facts
    (    Exists fun {inv : InventoryWitnesses} => Exists fun {u : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    And IsaWitness.ModelIface.Step.StepFacts (
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u
        c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.S3RunScope real (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S)
        inv u)
    (And (u.regs._PC.toNat % 4 = 0)
    (And (Exists fun k => Exists fun lvl => ∀ alt ∈ (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf u) (IsaWitness.Std.Translate.accessOf acc true)
      u.regs._PC).alts, alt.outcome = IsaWitness.Std.Translate.Outcome.fault k lvl)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
      real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s'))
      (Ne s'.regs.PSTATE.EL (BitVec.ofNat 2 0))))))))))))))))))))))))))))))))))))))))
    := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hal, hall, -, t, hrun, hel⟩ := faultBundle real
  refine ⟨_, _, I0, hI0, missingSysValid, inferInstance, ?_⟩
  repeat (first | refine ⟨s3V2Top_Facts, ?_⟩ | refine ⟨inferInstance, ?_⟩)
  exact ⟨_, _, c, acc, inferInstance, H, hcs, wr, hS, hal,
    hall, t, hrun, hel⟩

/-- D2479. A standalone fetch at the same cycle start takes an instruction abort. -/
theorem fetchException (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, __FetchInstr stF.regs._PC stF = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort stF t := by
  obtain ⟨c, acc, H, _, _, _, _, hall, _⟩ := faultBundle real
  exact (IsaWitness.Export.S4.s4_fetchInstr stF c acc H.ready H.syncCfg H.hacc H.tr
    H.hnoIllegal H.noResidual).2 hall
      (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness.pc]; decide)

/-- No decode follows the fault. The retry scope holds for any inventory. -/
theorem retryScope (real : Type) [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) : S3RetryScope real @LandScopeQ357S inv stF := by
  obtain ⟨c, acc, H, _, _, _, hal, hall, _⟩ := faultBundle real
  rintro sF sX drawn w _ _ ⟨s4, hr, hf, -⟩
  obtain ⟨_, hbad, -⟩ :=
    IsaWitness.Release.Export.FetchFaultAt.fetchFault_at H hr hal hall
  rw [hbad] at hf
  cases hf

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit
