/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextRWitnessWord
public import CertiFFI.Programs.Signer.Function.Card.ContractCardProofs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextR
/-!
# 3c-3 joint witness: `NextR.nextWordFactsR_of_views` at `stQ` (D2376, sve-b)

`nextR_hyps`: at the IRQ-pending `stQ` (the card at `0x80`, line word `0`, the card inventory),
`CodeR` (from the entry `XView` by `XView.toXViewR`), `CodeLeafOK` (isaw
`SvebCodeLeaf.codeLeafOK_of_code` from `XView`'s code image and separation), the PC tie, the
configuration facts (from `InvR`'s `S3HypFullG`), the alignment and word 0's six static facts
(all stated, reviewer-2 LOW-1) hold jointly, with the conclusion `NextWordFactsR`. A model
instance, not image-bound evidence.
The `stQ` entry facts are private copies of `ExitRWitness`'s (that file is edited separately).
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextRWitness
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Contract IsaWitness.Release.Export IsaWitness.Release.Export.CardExitHcr
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness (stQ)
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User
open IsaWitness.Std.Release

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

private theorem userSide_stQ : userSide stQ = userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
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

private theorem cardEntryU_stQ :
    CardEntryU CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64
      0x80#64 imgW (userSide stQ) := by
  rw [userSide_stQ]; exact cardEntryU_stS

private theorem objVA (i : Nat) (_hi : i < 32) :
    (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem cardEntryS_stQ : CardEntryS 0x80#64 0#64 0#64 stQ where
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
/-- **3c-3 W: `nextWordFactsR_of_views`'s hypotheses hold jointly** at `stQ` (line base `0x80`,
word `0`, the card inventory): `CodeR` (from `XView` by `XView.toXViewR`), `CodeLeafOK` (from
`XView`'s code image and separation by `codeLeafOK_of_code`), the PC tie, the configuration facts
(from `InvR`'s `S3HypFullG`), the alignment and word 0's static facts; and its conclusion. -/
theorem nextR_hyps :
    CodeR 0x80#64 stQ ∧ CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf.CodeLeafOK 0x80#64 stQ ∧
    stQ.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * 0) ∧
    (∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stQ = some acc ∧
      Translate.InScope stQ stQ.regs._PC acc c ∧ c.oaBits < 56) ∧
    stQ.regs._PC.toNat % 4 = 0 ∧
    (∃ f, classifyForm cw0 = some f ∧ (Words.invNoLs64 f).isSome) ∧
    LdxpOverlap128Word cw0 = false ∧
    ImpDefSysWord cw0 = false ∧
    EsbWord cw0 = false ∧
    WordOK357S cw0 ∧
    (∀ f0 f, classifyForm cw0 = some f0 →
      classifyFormAbove f0.seeIndex cw0 = some f → (Words.invNoLs64 f).isSome) ∧
    IsaWitness.Release.Export.S3RebuildR.NextWordFactsR Words.invNoLs64 stQ
      (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3) := by
  obtain ⟨⟨k, hk, -, hInv, hX⟩, -⟩ :=
    bodyXV_of_entry IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0 (real := Rat) Words.invNoLs64
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64 0x80#64 imgW
      stQ cardEntryU_stQ cardEntryS_stQ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.el
      (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have hX' := hX
  unfold XView at hX'
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ] at hX'
  have hR : CodeR 0x80#64 stQ := by
    have := (XView.toXViewR hX).1
    rwa [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ] at this
  have hL : CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf.CodeLeafOK 0x80#64 stQ :=
    CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf.codeLeafOK_of_code 0x80#64 stQ (by decide)
      (by decide) (fun j hj => ⟨_, _, _, _, hX'.1 j hj⟩) hX'.2.1
  have hp : stQ.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * 0) := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.pc]; decide
  have hS := (invR_of_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv).2.1
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.seeReset_stQ] at hS
  obtain ⟨c0, acc, H, -, -, -, -, -, -, -, -, -, -, hoa, -⟩ := hS
  have hIn : Translate.InScope stQ stQ.regs._PC acc c0 := by
    cases H.tr <;> assumption
  have hcfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stQ = some acc ∧
      Translate.InScope stQ stQ.regs._PC acc c ∧ c.oaBits < 56 :=
    ⟨c0, acc, H.hacc, hIn, hoa c0 hIn.cfg⟩
  have hal : stQ.regs._PC.toNat % 4 = 0 := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness.pc]; decide
  have cw : IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3) =
      words 0 := by decide +kernel
  obtain ⟨⟨f, h1, h2⟩, hl, hi, he, h3, hr⟩ := Words.word0_static
  have s1 : ∃ f, classifyForm (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0 0) (cb 0 1)
      (cb 0 2) (cb 0 3)) = some f ∧ (Words.invNoLs64 f).isSome := by
    rw [cw]; exact ⟨f, h1, Words.invNoLs64_of_full f (Words.form_noLs64 (by decide) h1) h2⟩
  have s6 : ∀ f0 f, classifyForm (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0 0)
      (cb 0 1) (cb 0 2) (cb 0 3)) = some f0 → classifyFormAbove f0.seeIndex
      (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3)) =
        some f → (Words.invNoLs64 f).isSome := by
    rw [cw]
    exact fun f0 g a b => Words.invNoLs64_of_full g (Words.formAbove_noLs64 (by decide) b)
      (hr f0 g a b)
  rw [← cw] at hl hi he h3
  exact ⟨hR, hL, hp, hcfg, hal, s1, hl, hi, he, h3, s6,
    nextWordFactsR_of_views hR hL (by decide) hp hcfg hal s1 hl hi he h3 s6⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextRWitness

end
