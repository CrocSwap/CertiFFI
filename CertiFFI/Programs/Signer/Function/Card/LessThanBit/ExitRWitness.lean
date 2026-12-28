/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractCardProofs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitness

D2376 V3a-1 W1 (reviewer-2): the joint witness of `ExitR.card_exit_irq_or_abort`'s hypotheses.
At the closed instance (`SveV1Closed.I0`, `Words.invNoLs64`, `real := Rat`) and the IRQ-pending
witness state `stQ` (surge's v1 `CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS` with the virtual timer's PPI pending), with
the v1 witness's card entry (`base = lb = 0x80`, `pa = pb = 0`, limbs `sealLR, 0, 0, 0`):
`InvR` at the entry's body index, `RouteQuiet` (TGE = 1), a model cycle from `seeReset stQ` that is
`ok`, and that cycle ends at EL2 (it takes the IRQ: `CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle.irqCycle`). `InvR` comes from
`Inv` (`bodyXV_of_entry` at `CardEntryU`/`CardEntryS`, transported from `stS` to `stQ` since they
differ only in `__GIC_Pending`) by `invR_of_inv`. This exercises arm (A) of the conclusion; arms (B)
and (C) are witnessed with V3b and V3a-1b (reviewer-2 W2). `exitRB_hyps` is the same for
`ExitRB.card_exit_classify` (V3a-1b), whose extra hypotheses (`ReadDescDisjoint`, the object
bounds, `HostCfg`) come from the
same `bodyXV_of_entry`, and `CfgAtControlLocal` is the closed `C2.cfgAtControlLocal`.

LABEL: a model instance (the v1-era LtbSealWitness states), not image-bound evidence: K4 does not
count it as a v1 citation (reviewer-2 LOW).
-/
open IsaWitness.Release.Export.CardExitHcr (RouteQuiet)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitness
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Contract IsaWitness.Release.Export IsaWitness.Release.Export.CardExitHcr
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness (stQ)
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User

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

theorem userSide_stQ : userSide stQ = userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
  have hc := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.cfgAt_stQ
  have hm := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.memOf_stQ
  have hr : OSWitness.Machine.userRegs stQ = OSWitness.Machine.userRegs CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
    unfold OSWitness.Machine.userRegs UserView.projRegs UserView.spsrAt UserView.elrAt stQ
    rfl
  have hmap : OSWitness.Machine.userMap stQ = OSWitness.Machine.userMap CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
    funext va
    simp only [OSWitness.Machine.userMap, OSWitness.Machine.readTranslation,
      OSWitness.Machine.fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, hc, hm]
  have hmem : OSWitness.Machine.userMem stQ = OSWitness.Machine.userMem CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
    funext va; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.el0ReadByte_stQ va
  simp only [userSide, hr, hmap, hmem]

theorem cardEntryU_stQ :
    CardEntryU CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64
      0x80#64 imgW (userSide stQ) := by
  rw [userSide_stQ]; exact cardEntryU_stS

private theorem objVA (i : Nat) (_hi : i < 32) :
    (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem cardEntryS_stQ : CardEntryS 0x80#64 0#64 0#64 stQ where
  rdd := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.readDescDisjoint
  leafA := fun i hi _ => by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ, objVA i hi]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.normalLeaf _ (by omega)
  leafB := fun i hi _ => by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ, objVA i hi]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.normalLeaf _ (by omega)
  walks := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]
    intro j _ c hc
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.readsBacked _ c hc _
  host := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; unfold HostCfg
    exact ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.regime, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.tge, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.irq⟩
  chip := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.chip
  os := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.maintained
  feat := ⟨by decide +kernel, by decide +kernel⟩
  run := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.entryRun
  cfgScope := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.cfgScope
  emu := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.emu
  user := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.userP
  cfg0 := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.cfg0
  btypeNext := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.btypeNext
  featOff := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  tlb := by decide +kernel
  a64 := by intro h; cases h

set_option maxHeartbeats 200000 in
/-- **W1: `card_exit_irq_or_abort`'s hypotheses hold jointly** at the IRQ-pending witness `stQ`,
and its cycle ends at EL2 (arm (A) exercised). -/
theorem exitR_hyps :
    ∃ (k : Nat) (t : State), k < 35 ∧
      InvR IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 (real := Rat) Words.invNoLs64
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 (track stQ.regs.gpr) k stQ ∧
      RouteQuiet (seeReset stQ).regs ∧
      (__TopLevel (real := Rat) () : SailM Unit) (seeReset stQ) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ t.regs.PSTATE.EL = 2#2 := by
  obtain ⟨⟨k, hk, -, hInv, -⟩, -⟩ :=
    bodyXV_of_entry IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 (real := Rat) Words.invNoLs64
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64 0x80#64 imgW
      stQ cardEntryU_stQ cardEntryS_stQ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.el
      (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  obtain ⟨t, hrun, hel, -⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle.irqCycle
  refine ⟨k, t, hk, invR_of_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv, ?_, ?_, ?_, hel⟩
  · rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact .inl CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.tge
  · rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact hrun Rat
  · rw [hel]; decide

set_option maxHeartbeats 200000 in
/-- **V3a-1b W1: `card_exit_classify`'s hypotheses hold jointly** at `stQ` (with `XView`'s
separation and bounds and
`HostCfg` at the entry, `CfgAtControlLocal` closed), and its cycle ends at EL2. -/
theorem exitRB_hyps :
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
    ∃ (k : Nat) (t : State), k < 35 ∧
      InvR IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 (real := Rat) Words.invNoLs64
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 (track stQ.regs.gpr) k stQ ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset stQ) ∧
      (track stQ.regs.gpr).x0.toNat + 40 ≤ 2 ^ 55 ∧ (track stQ.regs.gpr).x1.toNat + 40 ≤ 2 ^ 55 ∧
      HostCfg (seeReset stQ) ∧ RouteQuiet (seeReset stQ).regs ∧
      (__TopLevel (real := Rat) () : SailM Unit) (seeReset stQ) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ t.regs.PSTATE.EL = 2#2 := by
  obtain ⟨⟨k, hk, -, hInv, hX⟩, hHost⟩ :=
    bodyXV_of_entry IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 (real := Rat) Words.invNoLs64
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64 0x80#64 imgW
      stQ cardEntryU_stQ cardEntryS_stQ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.el
      (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  obtain ⟨t, hrun, hel, -⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle.irqCycle
  refine ⟨IsaWitness.Export.C2.cfgAtControlLocal, k, t, hk,
    invR_of_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv, hX.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, hHost,
    ?_, ?_, ?_, hel⟩
  · rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact .inl CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.tge
  · rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ]; exact hrun Rat
  · rw [hel]; decide

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitness
