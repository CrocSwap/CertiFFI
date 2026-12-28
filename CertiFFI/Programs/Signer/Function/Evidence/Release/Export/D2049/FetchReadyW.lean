/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyWDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyPair
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Card.Walk.Table

/-!
# `Release.Export.D2049.FetchReadyW`: joint witnesses (D2189) for `LineCert.FetchReadyOfReady`

At `LineCertS3`'s entry (`seeReset s0 = stK true`, word 0 of the CT0 card), with `Ready 0` from
`LineCert.readyInit` (as `w_readyInit`, `Site` trivial, at either entry `stK k`), and CT0's public
memory `pubK` (all but the secret limbs, `LtbCt0Scope.secK`; `pubK_secret`). The three side facts
come from the entry's fetch premise (`LtbCt0Ready.fetchReady_stK` at `pubK`, through
`LineCert.fetchSide_of_fetchReady`). The pair witness relates the two entries `stK true` /
`stK false` (different secret limb byte, `stK_secret_differs`) under `labK`.
-/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
open IsaWitness.Std.TwoRun (Lab SLab SLow Low)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000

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

/-- `pubK` is a real restriction: the secret limb byte `0x20008` is not public. -/
theorem pubK_secret : ¬ pubK 0x20008 := by
  intro h; apply h; unfold CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK; omega

/-- CT0's fetch premise at both entry states, at `pubK`. -/
private theorem frK (k : Bool) : IsaWitness.Release.TwoRun.FetchReady pubK (seeReset (stK k)) := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK k _
    (fun p h hs => by unfold CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK at hs; omega)

private theorem sideK (k : Bool) : LineCert.FetchSide pubK (seeReset (stK k)) :=
  LineCert.fetchSide_of_fetchReady (frK k)

private theorem codeAtK (k : Bool) :
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC (stK k) (stK k).regs._PC (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc]
  unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
  have h := fun i (h0 : 0x80 ≤ i) (hi : i < 0x180) =>
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.codeByte_stK k i h0 hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega) (by omega)).1, (h 0x81 (by omega) (by omega)).1,
    (h 0x82 (by omega) (by omega)).1, (h 0x83 (by omega) (by omega)).1,
    (h 0x80 (by omega) (by omega)).2, (h 0x81 (by omega) (by omega)).2,
    (h 0x82 (by omega) (by omega)).2, (h 0x83 (by omega) (by omega)).2⟩

private theorem nextK (k : Bool) :
    NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset (stK k))
      (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfg0_stK k,
    by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc]; decide, codeAtK k, ?_, hl, hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

private theorem regsK_seeReset (k : Bool) :
    (seeReset (stK k)).regs = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regsK := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK]

/-- `Ready 0` at either entry state (`LineCert.readyInit`, as `w_readyInit`). -/
private theorem readyK {real : Type} [SailReal real] [SailReal.Laws real] (k : Bool) :
    LineCert.Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord siteK 0 (seeReset (stK k)) :=
  LineCert.readyInit I0 hI0 _ _ _ (stK k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.maintained k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.entryRun k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgScope k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.emu k)
    (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK];
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userP k)
    (fun h => absurd h (by rw [regsK_seeReset]; decide +kernel)) (fun _ _ h => h) word0 (nextK k)
    (fun _ _ _ _ => by
      show (seeReset (stK k)).regs._PC = _
      rw [regsK_seeReset, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc]; decide)
    (by rw [regsK_seeReset]; decide +kernel)
    (by rw [regsK_seeReset]; decide +kernel)

/-- **D2189 joint witness of `FetchReadyOfReady.fetchReady_of_ready`**: word 0 of the CT0 card at
`stK true`, CT0's public memory. -/
theorem w_fetchReady_of_ready : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
      (k : Nat) (u : State) (pubMem : Nat → Prop),
      IsaWitness.Release.TwoRun.TablesPublic pubMem
        { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none } ∧
      (∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
        Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
          some (pa, upd) → ∀ i < 4, pubMem (pa + i)) ∧
      (∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' →
        c'.regime = .Regime_EL20) ∧
      LineCert.Ready I hI (real := real) inv words Site k u :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid,
    IsaWitness.Release.Export.FormInventory.fullInventory, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord,
    siteK, 0, seeReset (stK true), pubK, (sideK true).1, (sideK true).2.1,
    (sideK true).2.2, readyK true⟩

/-- **D2189 joint witness of `FetchReadyOfReady.fetchReady_of_s3`**: the same entry, its S3
hypotheses and fetched word from `Ready 0` (at the `Rat` carrier). -/
theorem w_fetchReady_of_s3 :
    ∃ (canon inv : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (pubMem : Nat → Prop),
      S3HypFullG canon inv u c acc ∧ fetchWord? u u.regs._PC = some w ∧
      u.regs._PC.toNat % 4 = 0 ∧
      IsaWitness.Release.TwoRun.TablesPublic pubMem
        { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none } ∧
      (∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
        Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
          some (pa, upd) → ∀ i < 4, pubMem (pa + i)) ∧
      (∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' →
        c'.regime = .Regime_EL20) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c0, acc, H, -, -, -, -, -, -, hX⟩ := readyK (real := Rat) true
  obtain ⟨-, -, -, -, hw, hal, -⟩ := hX
  exact ⟨_, _, _, c0, acc, _, pubK, H, hw, hal, sideK true⟩

private theorem withS3Facts' {P : Prop} (h : P) :
    @WithS3Facts _ _ I0 hI0 missingSysValid P :=
  ⟨modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate, arch_ArchFacts_Translate_PropsWalk,
    arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet, step_S3ExecChain, step_S3MemHelpers,
    arch_S3Fetch, modelFacts_Add_PairReads, arch_ArchFacts_Translate_L2_TopAddr,
    arch_ArchFacts_Translate_L2_TopFull, arch_ArchFacts_Translate_L2_TopFrame,
    arch_ArchFacts_Translate_WpDet, arch_ArchFacts_Translate_L2_Loop,
    arch_ArchFacts_Translate_L2_Pre, arch_ArchFacts_Translate_L2_AFDB,
    arch_ArchFacts_Translate_L2_Igp, arch_ArchFacts_Translate_L2_S1Top,
    arch_ArchFacts_Translate_L2_Tail, arch_ArchFacts_Fetch_FetchTransport,
    arch_ArchFacts_Fetch_FetchControl, s3V2Top_Facts, s3V2Top_Leaves,
    arch_ArchFacts_Exception_RestoreAlg, arch_ArchFacts_Exception_RestoreCompose,
    arch_ArchFacts_Exception_RestoreComposeMono, modelFacts_Model_EndOfDecode,
    arch_ArchFacts_Debug_Off_Pmu, step_UserEndFrame, modelFacts_Model_LocFrame_Restore, h⟩

/-- **D2189 joint witness of `LineCert.fetchSide_of_fetchReady`**: CT0's fetch premise at the entry
`stK true`, at CT0's public memory `pubK`. -/
theorem w_fetchSide_of_fetchReady :
    ∃ (pubMem : Nat → Prop) (u : State), IsaWitness.Release.TwoRun.FetchReady pubMem u :=
  ⟨pubK, _, frK true⟩

/-- `labK`'s public memory is non-constant (reviewer-2 LOW-A): the card's first code byte is public,
the secret limb byte `0x20008` is not. -/
theorem labK_nonconst : _root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW.labK.pubMem 0x80 ∧ ¬ _root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW.labK.pubMem 0x20008 :=
  ⟨fun hs => by unfold CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK at hs; omega, pubK_secret⟩

/-- The two entry states, which differ in a secret limb byte, are low at `labK`. -/
private theorem lowK : Low labK (stK true) (stK false) :=
  ⟨IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regsK,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK_choice true false,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK_occ true false,
    fun pa h => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.mem_stK_low true false pa h, trivial,
    trivial⟩

/-- The two entry states differ at the public-memory boundary: the secret limb byte. -/
theorem stK_secret_differs : (stK true).mem.get? 0x20008 ≠ (stK false).mem.get? 0x20008 :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.limbs_differ

/-- **D2189 joint witness of `LineCert.fetchReady_pair`**: the one-word line at `0x80` (word 0 of
the CT0 card), the two entry states `stK true` / `stK false` (different secret limb), low at `labK`
(PC and `x1` public, CT0's public memory). -/
theorem w_fetchReady_pair : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ FetchPairHyps I hI real) := by
  intro real _ _
  have hs : ∀ k : Bool, LineCert.lineSInv I0 hI0 (real := real)
      IsaWitness.Release.Export.FormInventory.fullInventory CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord
      siteK regsP 1 0x80#64 0#64 finK 0 (stK k) := fun k =>
    ⟨fun _ => ⟨by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc]; decide,
        by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK], readyK k⟩,
      fun h => absurd (by decide) h,
      by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK]
         exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.quiet⟩
  exact ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts' ⟨arch_S3Interrupt,
    step_S3SyncEnd, IsaWitness.Release.Export.FormInventory.fullInventory,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, siteK, regsP, 1, 0x80#64,
    0#64, finK, fun _ => labK, 0, by decide, stK true, stK false,
    ⟨lowK, hs true, hs false⟩, sideK true, sideK false⟩⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW
