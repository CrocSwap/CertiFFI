/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
public import CertiFFI.Card.Bridge.Release.Export.DrawsPure
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSyncEnd
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpMissing
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Export Sail ArmFull ArmFull.Functions IsaWitness.Std.Leak
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Forms.Impl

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

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts
    IsaWitness.Release.Export.FormInventory.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

set_option maxRecDepth 40000

open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64)

set_option maxHeartbeats 1800000 in
/-- A non-raising LDP with an unreadable first byte cannot finish at EL0.
Shared by the word-1 V2g test and the word-0 V3b card witness. -/
theorem exitOfMissing {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State} {w0 : BitVec 32}
    (B : Start real IsaWitness.Release.Export.FormInventory.fullInventory s c acc w0 sF)
    (hst : seeReset s = s) (hal : s.regs._PC.toNat % 4 = 0)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (host : ∀ x c', Translate.cfgAt s x = some c' → c'.regime = .Regime_EL20)
    (bt : s.regs.PSTATE.BTYPE = 0#2)
    (fetch : fetchWord? s s.regs._PC = some w0)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w0 = true)
    (cls : classifyForm w0 = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (enc : Forms.LoadStore.LdpOffset.encode x = w0)
    (sf : x.sf = 1#1) (ov : Forms.LoadStore.LdpOffset.ovLDP x = false) (rn : x.Rn.toNat ≠ 31)
    (lo : (rd64 x.Rn s.regs + Forms.LoadStore.LdpOffset.offset x).toNat + 16
      ≤ 2 ^ 55)
    (miss : (Translate.el0ReadByte? s (rd64 x.Rn s.regs +
      Forms.LoadStore.LdpOffset.offset x + BitVec.ofNat 64 0)).isSome = false) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ 0#2 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have H := B.H
  rw [hst] at H
  have hIn : Translate.InScope s s.regs._PC acc c := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) := by
    rw [hst]
    exact ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? (seeReset s) (seeReset s).regs._PC =
      some w0 := by
    rw [hst]; exact fetch
  have hw : ∀ (sF sX : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) (f : Form),
      ReachExec (seeReset s) sF sX drawn w → classifyForm w = some f →
        f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 := by
    rintro sF' sX drawn w f ⟨s4, hRF, hF, -⟩ hf
    obtain ⟨sF'', h⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach B.H hRF hfw sc
    rw [h] at hF
    cases hF
    exact IsaWitness.Release.Export.CardNoRetry.nonRaiser_of_word nr f hf
  obtain ⟨-, t, hrun, hout, -⟩ := IsaWitness.Std.Cycle.Proof.s3ClassifiedScopedV2_proved real
    IsaWitness.Release.Export.FormInventory.fullInventory _ c acc B.H B.hcs B.hWR B.hRS
  refine ⟨t, by rw [← hst]; exact hrun, ?_⟩
  intro h0
  rcases hout with hout | hnr
  · have huc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s t :=
      ⟨hrun, hout, fun cls hc => IsaWitness.Release.Export.CardCycle.cycleExc_el_ne0 hc h0, h0⟩
    have H' : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s) c acc := by
      rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full]; exact B.H
    have hres := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.ldp_res_of_cycle I0 hI0 C2.cfgAtControlLocal
      S4.s4_fetchInstr H' (by rw [hst]; exact sep)
      (by rw [hst]; exact host) (by rw [hst]; exact bt) huc w0
      B.hfetch cls
      x enc sf ov rn
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by rw [hst]; exact lo)
      0 (by decide)
    rw [hst, miss] at hres
    cases hres
  · exact absurd hnr (IsaWitness.Release.Export.CardNoRetry.not_noTargetRetry
      (fun _ _ h => h) hw)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpMissing
