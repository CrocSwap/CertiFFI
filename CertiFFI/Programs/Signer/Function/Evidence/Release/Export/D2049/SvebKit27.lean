/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardExitHcr
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqCycle
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
/-!
# `Release.Export.D2049.SvebKit27`: D2049 witnesses for the IRQ exit rows (D2189 P1)

`CardExitHcr.el_ne0_irq` and `CardExitHcr.el_ne0_interrupt_hcr` share one joint type, met at the
lessThanBit entry with an IRQ pending, `LtbIrqWitness.stP` (`stC` with the CNTV interrupt
pending at the GIC), whose Sail cycle really takes the IRQ (`LtbIrqCycle.irqCycle`: EL2, IRQ
vector slot). The S3 start set at `stP` is `S3RebuildStart.start_of_entry` on `stP`'s recorded
entry premises (`chip`, `maintained`, `entryRun`, `cfgScope`, `emu`, `userP`, `cfg0`, the code
bytes from `readByte`) and word 0's static facts (`LineCertS3.static0`); the word is
`LDP x8, x11, [x1, #8]` (`cardWord 0`), whose `FormRunOkAt` is `LineCert.armLdp` from its site
(`siteLdp_of_view`: X1 = 0 at `stP`, the 16 bytes at VA 8 read zero). `RouteQuiet` holds by
`HCR_EL2.TGE = 1` (`LtbIrqWitness.tge`).
-/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit27
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness (stP)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (cb word0 static0 x0F s4F cclF)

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

theorem pc_stP : stP.regs._PC = 0x80#64 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.pc

/-- Word 0's bytes at `stP`'s PC, read and fetchable at EL0. -/
theorem codeAtP : IsaWitness.Release.Export.CodeFetchView.CodeAtPC stP stP.regs._PC
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [pc_stP]
  unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
  have h := fun i (hi : i < 0x180) => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.readByte i hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega)).1, (h 0x81 (by omega)).1, (h 0x82 (by omega)).1,
    (h 0x83 (by omega)).1, (h 0x80 (by omega)).2, (h 0x81 (by omega)).2,
    (h 0x82 (by omega)).2, (h 0x83 (by omega)).2⟩

/-- Word 0's `NextWordFacts` at `stP`, over the full inventory. -/
theorem nextP : NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset stP)
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.seeReset_stP]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.cfg0, by rw [pc_stP]; decide, codeAtP, ?_, hl,
    hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0) (cb 1) (cb 2)
      (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

/-- Word 0's 16 data bytes at `stP` (X1 = 0, VA 8): zero. -/
theorem viewP : CertiFFI.Card.Rules.Release.Export.LineCert.LdpView
    (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn stP.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F) 0 0 stP := by
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn stP.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F = 0x8#64 := by decide +kernel
  rw [hva]
  have key : ∀ i < 16, (0x8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x8 + i) := by
    decide
  have hb : ∀ i < 16, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte (0x8 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 0 0).extractLsb' (8 * i) 8 := by decide +kernel
  refine ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.readDescDisjoint, fun i hi => ?_,
    fun i hi => ?_, by decide⟩
  · rw [key i hi, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.readByte _ (by omega)).1, hb i hi]
  · rw [key i hi]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.normalLeaf _ (by omega)

theorem nonRaiser0 :
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) = true := by decide +kernel

/-- **The IRQ start set at `stP`**: S3's hypotheses and scopes, word 0 fetched with its fetch
scope and `FormRunOkAt`, and the real cycle from `stP`, which takes the IRQ (EL2). -/
theorem irqBundle (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory stP c acc ∧
      CfgScope stP ∧ WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory stP c acc ∧
      S3RunScope real @LandScopeQ357S IsaWitness.Release.Export.FormInventory.fullInventory stP ∧
      fetchWord? stP stP.regs._PC = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) ∧
      IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF stP ∧
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.FormInventory.fullInventory stP
        (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) stP = .ok () t ∧
        t.regs.PSTATE.EL ≠ 0#2 := by
  have hst := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.seeReset_stP
  obtain ⟨c, acc, sF, B⟩ := start_of_entry (real := real)
    (inv := IsaWitness.Release.Export.FormInventory.fullInventory) (s := stP)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.chip)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.maintained)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.entryRun)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.cfgScope)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.emu)
    (by rw [hst]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.userP) nextP
    (fun h => absurd h (by rw [hst]; decide +kernel)) (fun _ _ h => h)
  have H := B.H
  have hcs := B.hcs
  have hWR := B.hWR
  have hRS := B.hRS
  rw [hst] at H hcs hWR hRS
  have hIn : InScope stP stP.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF stP :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [pc_stP]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw :
      fetchWord? stP stP.regs._PC = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) := by
    rw [← word0]; exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code codeAtP
  have hs := CertiFFI.Card.Rules.Release.Export.LineCert.siteLdp_of_view
    (inv := IsaWitness.Release.Export.FormInventory.fullInventory) cclF s4F x0F 0 0
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) H
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.btype viewP
  have hc : IsaWitness.Forms.Export.Inventory.canon I0 hI0 =
      IsaWitness.Release.Export.FormInventory.fullInventory :=
    IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0
  rw [← hc] at H
  have hok := CertiFFI.Card.Rules.Release.Export.LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 hs
  obtain ⟨t, hrun, hel2, -⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqCycle.irqCycle
  exact ⟨c, acc, H, hcs, hWR, hRS, hfw, sc, hok, t, hrun real, by rw [hel2]; decide⟩

/-- D2049 joint witness of `CardExitHcr.el_ne0_irq`: the IRQ cycle from `stP`. -/
theorem w_el_ne0_irq :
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
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open
    (Exists fun {inv} =>
    Exists fun {u} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG
    (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv u)
    (Exists fun w0 =>
    And
    (Eq
    (IsaWitness.Std.UserView.fetchWord? u u.regs._PC)
    (Option.some w0))
    (And
    (IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF u)
    (And
    (IsaWitness.Release.Export.CardCycle.FormRunOkAt
    real inv u w0)
    (And
    (Eq
    (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
    w0)
    Bool.true)
    (And
    (IsaWitness.Release.Export.CardExitHcr.RouteQuiet
    u.regs)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
    real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s')) (Ne s'.regs.PSTATE.EL
    (BitVec.ofNat 2 0)))))))))))))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hfw, sc, hok, t, hrun, hel⟩ := irqBundle real
  exact ⟨_, _, I0, hI0, missingSysValid, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    s3V2Top_Facts, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, c, acc, H, hcs, wr, hS, _, hfw, sc, hok,
    nonRaiser0,
    Or.inl CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.tge, t, hrun, hel⟩

/-- D2049 joint witness of `CardExitHcr.el_ne0_interrupt_hcr`: the IRQ cycle from `stP`. -/
theorem w_el_ne0_interrupt_hcr :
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
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
    (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts
    (And IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open
    (Exists fun {inv} =>
    Exists fun {u} =>
    Exists fun {c} =>
    Exists fun {acc} =>
    And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG
    (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (And (IsaWitness.Std.Cycle.Proof.CfgScope u)
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv u c acc)
    (And
    (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv u)
    (Exists fun w0 =>
    And
    (Eq
    (IsaWitness.Std.UserView.fetchWord? u u.regs._PC)
    (Option.some w0))
    (And
    (IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF u)
    (And
    (IsaWitness.Release.Export.CardCycle.FormRunOkAt
    real inv u w0)
    (And
    (Eq
    (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
    w0)
    Bool.true)
    (And
    (IsaWitness.Release.Export.CardExitHcr.RouteQuiet
    u.regs)
    (Exists fun {s' : IsaWitness.Std.State} => And (Eq ((ArmFull.Functions.__TopLevel (real :=
    real) Unit.unit : SailM Unit) u) (EStateM.Result.ok Unit.unit s')) (Ne s'.regs.PSTATE.EL
    (BitVec.ofNat 2 0)))))))))))))))))))))))))))) := by
  intro real _ _
  obtain ⟨c, acc, H, hcs, wr, hS, hfw, sc, hok, t, hrun, hel⟩ := irqBundle real
  exact ⟨_, _, I0, hI0, missingSysValid, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    s3V2Top_Facts, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, c, acc, H, hcs, wr, hS, _, hfw, sc, hok,
    nonRaiser0,
    Or.inl CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness.tge, t, hrun, hel⟩

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit27
