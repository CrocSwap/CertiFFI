/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory

public import IsaWitness.Release.Export.TwoRunCardFetchOk
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25
public import IsaWitness.Release.Export.D2049.RatCarrier
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.SvebCanon

/-!
# `Release.Export.D2049.IrqwV2f4Kit`: D2049 witness for `CardFetchOk.el0_fetch_ok` (D2376 V2f-4)

At W11's real `ADD X0, X0, #0` cycle from `seeReset W11.st` (`SvebKit25.w11Facts`, `run_w11`):
the cycle ends at EL0, export instance `SveV1Closed.I0` (`canon I0 hI0 = fullInventory`), every
carrier (the allowlisted `SailReal.Laws` hoists `real`).
-/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section

open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CardFetchOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open IsaWitness.Release.Export.D2049.RatCarrier
open CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25
open IsaWitness.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.IrqwV2f4Kit

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.SveV1Closed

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

/-- D2049 joint witness of `CardFetchOk.el0_fetch_ok`: W11's ADD cycle, which ends at EL0. -/
theorem w_el0_fetch_ok :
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
    (    Exists fun {inv : InventoryWitnesses} => Exists fun {u : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u
        c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.S3RunScope real (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S)
        inv u)
    (And (u.regs._PC.toNat % 4 = 0)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
      real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s'))
      (Eq s'.regs.PSTATE.EL (BitVec.ofNat 2 0)))))))))))))))))))))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, -, -, -, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25.w11Facts real
  obtain ⟨t, hrun, hel⟩ := CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25.run_w11 real
  have H' : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      IsaWitness.Release.Export.FormInventory.fullInventory
      (seeReset CertiFFI.Card.Tests.State.W11.st) c acc := by
    rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full]; exact H
  have hal : (seeReset CertiFFI.Card.Tests.State.W11.st).regs._PC.toNat % 4 = 0 := by
    rw [CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st]; decide +kernel
  refine ⟨_, _, I0, hI0, missingSysValid, inferInstance, ?_⟩
  repeat (first | refine ⟨s3V2Top_Facts, ?_⟩ | refine ⟨inferInstance, ?_⟩)
  exact ⟨_, _, c, acc, H', hcs, wr, hS, hal, t, hrun, hel⟩

/-- D2049 joint witness of `CardFetchOk.fetch_mapped_of_allOk`: W11's state, whose fetch
translation is the mapped arm (`CardFetchOk.allOk_of_el0` on its real cycle, which ends at EL0). -/
theorem w_fetch_mapped_of_allOk :
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (    Exists fun {inv : InventoryWitnesses} => Exists fun {u : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc : AccessDescriptor} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u
        c acc)
    (And (u.regs._PC.toNat % 4 = 0)
    (IsaWitness.Release.Export.CardFetchOk.FetchAllOk u c acc))))) := by
  letI : Sail.SailReal Rat := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI : Sail.SailReal.Laws Rat := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, H, hcs, wr, hS, -, -, -, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25.w11Facts Rat
  obtain ⟨t, hrun, hel⟩ := CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25.run_w11 Rat
  have H' : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      IsaWitness.Release.Export.FormInventory.fullInventory
      (seeReset CertiFFI.Card.Tests.State.W11.st) c acc := by
    rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full]; exact H
  have hal : (seeReset CertiFFI.Card.Tests.State.W11.st).regs._PC.toNat % 4 = 0 := by
    rw [CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st]; decide +kernel
  have ok := IsaWitness.Release.Export.CardFetchOk.allOk_of_el0 I0 hI0 H' hcs wr hS hal hrun hel
  exact ⟨_, _, I0, hI0, missingSysValid, inferInstance, inferInstance, inferInstance,
    _, _, c, acc, H', hal, ok⟩

end CertiFFI.Card.Rules.Release.Export.D2049.IrqwV2f4Kit
