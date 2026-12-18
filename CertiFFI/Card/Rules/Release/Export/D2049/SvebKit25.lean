/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.CardNoRetryG
public import CertiFFI.Card.Rules.Release.Export.CardJoinKit
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
/-!
# `Release.Export.D2049.SvebKit25`: D2049 witnesses for the card progress rows (D2189 P1)

All at W11's real `ADD X0, X0, #0` cycle from `W11.st`: `w11Facts` is the hypothesis set
`CardW11.userCycle_w11` assembles (the `start_of_entry_W11` bundle's S3 hypotheses, scope and
retry facts, W11's quiet pending state, the fetched word 0x91000000 with its fetch scope, and
`FormRunOkAt` from `CardRegArm.regArm`). It witnesses `CardCore.progress_of_code`,
`CardCore.progress_core` (word pinned by `fetch_ok_of_reach`), `CardNoRetryG.progress_of_codeG`
and `CardJoinKit.userCycle_of_run` (export instance `SveV1Closed.I0`, `canon I0 hI0 =
fullInventory`; the run is W11's real cycle, which ends at EL0).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardProgress
open CertiFFI.Card.Rules.Release.Export.CardRegArm
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25
open CertiFFI.Card.Tests.State
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Tests.State.W11
open Sail ArmFull ArmFull.Functions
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

/-- The closed S3 V2 facts at `fullInventory`. -/
theorem s3Facts :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- **W11's progress hypotheses**, as `CardW11.userCycle_w11` assembles them. -/
theorem w11Facts (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
        IsaWitness.Release.Export.FormInventory.fullInventory (seeReset st) c acc ∧
      CfgScope (seeReset st) ∧
      WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory (seeReset st) c acc ∧
      S3RunScope real @LandScopeQ357S IsaWitness.Release.Export.FormInventory.fullInventory
        (seeReset st) ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (seeReset st).regs ∧
      fetchWord? (seeReset st) (seeReset st).regs._PC = some 0x91000000#32 ∧
      IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset st) ∧
      FormRunOkAt real IsaWitness.Release.Export.FormInventory.fullInventory (seeReset st)
        0x91000000#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 real
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have H := B.H
  rw [hst] at H
  have hIn : InScope st st.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF st :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [hpc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? st st.regs._PC = some 0x91000000#32 := by
    rw [← hw]; exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code_st
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hbt : st.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  have hok :
      FormRunOkAt real IsaWitness.Release.Export.FormInventory.fullInventory st 0x91000000#32 :=
    CertiFFI.Card.Rules.Release.Export.CardRegArm.regArm
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl
      (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl st 0x91000000#32
      (by decide +kernel) _ _ [3921, 3922, 3923]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false addX)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false addX) addX encode_addX
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _ addX _ _ _ (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false addX) real)
      (addImm_el addX)
      (fun _ _ _ reach s' hs' => by
        have h := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_bti hS4
          IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex H reach hbt
        unfold btiFault at h ⊢; rw [hs']; exact h)
      hS4 H
  have hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend st.regs :=
    CertiFFI.Card.Rules.Release.Export.CardProgress.quietPend_w11
  refine ⟨c, acc, B.H, B.hcs, B.hWR, B.hRS, ?_, ?_, ?_, ?_⟩ <;> rw [hst]
  · exact hq
  · exact hfw
  · exact sc
  · exact hok

/-- Every word a cycle from `seeReset s` reaches is the fetched one. -/
private theorem reach_w11 {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {w0 : BitVec 32} (H : S3HypFullG canon inv (seeReset s) c acc)
    (hw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w0)
    (sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s)) :
    ∀ sF sX drawn w, ReachExec (seeReset s) sF sX drawn w → w = w0 := by
  rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
  obtain ⟨sF', h⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hRF hw sc
  rw [h] at hF
  cases hF
  rfl

/-- W11's real cycle runs from `seeReset W11.st` and ends at EL0. -/
theorem run_w11 (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) (seeReset st) =
      .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨t, hrun, hout, hnoexc, -⟩ := userCycle_w11 real
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr _ _ _ _ _ _ _ _ _ _ _ _ hfin => exact ⟨t, hrun, hfin⟩

/-- D2049 joint witness of `CardCore.progress_of_code`:
W11's ADD cycle (`w11Facts`). -/
theorem w_progress_of_code :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    And IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (Exists fun {canon} =>
    And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts canon)
    (Exists fun {inv} =>
    Exists fun {s} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv (IsaWitness.Std.Cycle.seeReset s) c
    acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv (IsaWitness.Std.Cycle.seeReset s) c
    acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv
    (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend
    (IsaWitness.Std.Cycle.seeReset s).regs)
    (Exists fun w0 =>
    And
    (Eq
    (IsaWitness.Std.UserView.fetchWord? (IsaWitness.Std.Cycle.seeReset s)
    (IsaWitness.Std.Cycle.seeReset s).regs._PC)
    (Option.some w0))
    (And
    (IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF
    (IsaWitness.Std.Cycle.seeReset s))
    (And
    (CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv
    (IsaWitness.Std.Cycle.seeReset s) w0)
    (And
    (Eq (CertiFFI.Card.Rules.Release.Export.CardNoRetry.NonRaiserWord w0)
    Bool.true)
    (∀ (f : IsaWitness.Std.Form) (W : IsaWitness.Std.FormWitness f),
    Eq (inv f) (Option.some W) →
    Eq (IsaWitness.Release.Export.FormInventory.fullInventory f)
    (Option.some W))))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hq, hfw, sc, hok⟩ := w11Facts real
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, inferInstance, s3Facts, _, _, c, acc, H, hcs,
    wr, hS, hq, _, hfw, sc, hok, CertiFFI.Card.Rules.Release.Export.CardNoRetry.nonRaiser_w11,
    fun _ _ h => h⟩

/-- D2049 joint witness of `CardCore.progress_core`:
W11's ADD cycle (`w11Facts`). -/
theorem w_progress_core :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    And IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (Exists fun {canon} =>
    And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts canon)
    (Exists fun {inv} =>
    Exists fun {s} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv (IsaWitness.Std.Cycle.seeReset s) c
    acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv (IsaWitness.Std.Cycle.seeReset s) c acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend
    (IsaWitness.Std.Cycle.seeReset s).regs)
    (Exists fun w0 =>
    And
    (∀ (sF sX : IsaWitness.Std.State) (drawn : Prod ArmFull.__InstrEnc (BitVec 32))
    (w : BitVec 32),
    IsaWitness.Std.Cycle.ReachExec (IsaWitness.Std.Cycle.seeReset s) sF sX drawn
    w →
    Eq w w0)
    (And
    (CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv
    (IsaWitness.Std.Cycle.seeReset s) w0)
    (And (Eq (CertiFFI.Card.Rules.Release.Export.CardNoRetry.NonRaiserWord w0) Bool.true)
    (And
    (∀ (f : IsaWitness.Std.Form) (W : IsaWitness.Std.FormWitness f),
    Eq (inv f) (Option.some W) →
    Eq (IsaWitness.Release.Export.FormInventory.fullInventory f)
    (Option.some W))
    (∀ (s4 : IsaWitness.Std.State)
    (drawn : Prod ArmFull.__InstrEnc (BitVec 32)),
    IsaWitness.Std.Cycle.ReachFetch (IsaWitness.Std.Cycle.seeReset s) s4
    drawn →
    Exists fun r =>
    Exists fun sF =>
    Eq
    (ArmFull.Functions.__FetchInstr
    (IsaWitness.Std.Cycle.seeReset s).regs._PC s4)
    (EStateM.Result.ok r sF)))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hq, hfw, sc, hok⟩ := w11Facts real
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    inferInstance, s3Facts, _, _, c, acc, H, hcs, wr, hS, hq, _, reach_w11 H hfw sc, hok,
    CertiFFI.Card.Rules.Release.Export.CardNoRetry.nonRaiser_w11, fun _ _ h => h,
    fun s4 drawn hr =>
      (IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr hfw sc).elim
        fun sF h => ⟨_, sF, h⟩⟩

/-- D2049 joint witness of `CardNoRetryG.progress_of_codeG`:
the export instance `I0` at W11's ADD cycle. -/
theorem w_progress_of_codeG :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    And IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI))
    (Exists fun {inv} =>
    Exists fun {s} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG
    (IsaWitness.Forms.Export.Inventory.canon I hI) inv
    (IsaWitness.Std.Cycle.seeReset s) c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv
    (IsaWitness.Std.Cycle.seeReset s) c acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv
    (IsaWitness.Std.Cycle.seeReset s))
    (And
    (IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend
    (IsaWitness.Std.Cycle.seeReset s).regs)
    (Exists fun w0 =>
    And
    (Eq
    (IsaWitness.Std.UserView.fetchWord?
    (IsaWitness.Std.Cycle.seeReset s)
    (IsaWitness.Std.Cycle.seeReset s).regs._PC)
    (Option.some w0))
    (And
    (IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF
    (IsaWitness.Std.Cycle.seeReset s))
    (And
    (CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv
    (IsaWitness.Std.Cycle.seeReset s) w0)
    (Eq (CertiFFI.Card.Rules.Release.Export.CardNoRetry.NonRaiserWord w0)
    Bool.true))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hq, hfw, sc, hok⟩ := w11Facts real
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
  have hc : IsaWitness.Forms.Export.Inventory.canon CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0 =
        IsaWitness.Release.Export.FormInventory.fullInventory :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.canon_eq_full _ _
  rw [← hc] at H
  exact ⟨_, _, CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts, _, _, c, acc, H, hcs,
    wr, hS, hq, _, hfw, sc, hok, CertiFFI.Card.Rules.Release.Export.CardNoRetry.nonRaiser_w11⟩

/-- D2049 joint witness of `CardJoinKit.userCycle_of_run`:
the export instance `I0` and W11's real ADD cycle, which ends at EL0. -/
theorem w_userCycle_of_run :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
    Exists fun {Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop} =>
    Exists fun {V : IsaWitness.Std.Prog → Prop} =>
    Exists fun (I : IsaWitness.Forms.Api.Instance @Q V) =>
    Exists fun (hI : I.data = IsaWitness.Forms.Export.data) =>
    Exists fun [IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V] =>
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts
    (And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
    (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
    (And IsaWitness.Cycle.Proof.S3V2Top.Leaves
    (And (IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI))
    (Exists fun {inv} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    Exists fun {p} =>
    Exists fun {t} =>
    And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG
    (IsaWitness.Forms.Export.Inventory.canon I hI) inv
    (IsaWitness.Std.Cycle.seeReset p) c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset p))
    (And
    (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv
    (IsaWitness.Std.Cycle.seeReset p) c acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv
    (IsaWitness.Std.Cycle.seeReset p))
    (Exists fun w0 =>
    And
    (Eq
    (IsaWitness.Std.UserView.fetchWord?
    (IsaWitness.Std.Cycle.seeReset p)
    (IsaWitness.Std.Cycle.seeReset p).regs._PC)
    (Option.some w0))
    (And
    (IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF
    (IsaWitness.Std.Cycle.seeReset p))
    (And
    (Eq (CertiFFI.Card.Rules.Release.Export.CardNoRetry.NonRaiserWord w0)
    Bool.true)
    (And
    (Eq
    ((ArmFull.Functions.__TopLevel (real := real) Unit.unit : SailM Unit)
    (IsaWitness.Std.Cycle.seeReset p))
    (EStateM.Result.ok Unit.unit t))
    (Eq t.regs.PSTATE.EL (BitVec.ofNat 2 0))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hq, hfw, sc, hok⟩ := w11Facts real
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
  have hc : IsaWitness.Forms.Export.Inventory.canon CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0 =
        IsaWitness.Release.Export.FormInventory.fullInventory :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.canon_eq_full _ _
  rw [← hc] at H
  obtain ⟨t, hrun, hel⟩ := run_w11 real
  exact ⟨_, _, CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts, _, c, acc, _, t, H, hcs, wr, hS, _,
    hfw, sc, CertiFFI.Card.Rules.Release.Export.CardNoRetry.nonRaiser_w11, hrun, hel⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit25
