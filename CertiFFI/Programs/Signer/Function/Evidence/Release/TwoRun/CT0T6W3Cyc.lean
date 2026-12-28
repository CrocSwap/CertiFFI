/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit11
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Cyc`: the LDP cycle at both entry states (T6 (3), W3)

`LineCertS3`'s cycle at `stK true`, for either entry state `stK k`: the S3 start `Ready 0` at
word 0 (whose 16-byte pair at VA `0x48` is `(lo0 k, 0)`, the secret limb byte), a user cycle
(`cycK`), the cycle's read frame and word 1's facts after it (`nextK`), and, by
`LineCert.rebuild_of_next`, the S3 start `Ready 1` at the next SEE reset (`ready1K`). Not a CT0
claim.
-/

open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SvebM1b (btLocs cfg_of_seeAgree el0_seeReset formAvoidsOkPL_mem ldp_gprR)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.LineCert (siteReg siteLdp LdpView Ready)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (cb word0 static0 x0F hout1 s4F cclF pnsF regs1
  word1 static1)
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

variable (k : Bool)

theorem pcK : (stK k).regs._PC = 0x80#64 := by rw [LtbCt0Witness.regs_stK]; exact LtbCt0Witness.pc

theorem codeAtK : CodeFetchView.CodeAtPC (stK k) (stK k).regs._PC (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [pcK]
  unfold CodeFetchView.CodeAtPC
  have h := fun i (h0 : 0x80 ≤ i) (hi : i < 0x180) => LtbCt0Witness.codeByte_stK k i h0 hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega) (by omega)).1, (h 0x81 (by omega) (by omega)).1,
    (h 0x82 (by omega) (by omega)).1, (h 0x83 (by omega) (by omega)).1,
    (h 0x80 (by omega) (by omega)).2, (h 0x81 (by omega) (by omega)).2,
    (h 0x82 (by omega) (by omega)).2, (h 0x83 (by omega) (by omega)).2⟩

/-- Word 0's `NextWordFacts` at the entry `stK k`, over the full inventory. -/
theorem next0K : NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset (stK k))
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [LtbCt0Witness.seeReset_stK]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨LtbCt0Witness.cfg0_stK k, by rw [pcK]; decide, codeAtK k, ?_, hl, hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

theorem ls64K : featureAt (seeReset (stK k)).regs .FEAT_LS64 = false := by
  rw [LtbCt0Witness.seeReset_stK, LtbCt0Witness.regs_stK]; decide +kernel
theorem btypeK : (seeReset (stK k)).regs.PSTATE.BTYPE = 0#2 := by
  rw [LtbCt0Witness.seeReset_stK, LtbCt0Witness.regs_stK]; decide +kernel
theorem btnK : Register.BTypeNext.get (seeReset (stK k)).regs = 0#2 := by
  rw [LtbCt0Witness.seeReset_stK, LtbCt0Witness.regs_stK]; decide +kernel
theorem chipK : ChipPremises (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.chip k
theorem osK : OsMaintainedPremises (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.maintained k
theorem runK : EntryRun (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.entryRun k
theorem cfgScopeK : CfgScope (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.cfgScope k
theorem emuK : ModelEmulatorOff (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.emu k
theorem userPK : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset (stK k)) := by
  rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.userP k
theorem quietK : QuietPend (stK k).regs := by
  rw [LtbCt0Witness.regs_stK]; exact LtbCt0Witness.quiet

/-- Word 0's pair's low limb at `stK k` (VA `0x48`: the secret limb byte of `b`). -/
def lo0 : BitVec 64 := if k then 0 else 1

theorem va0K : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset (stK k)).regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F = 0x48#64 := by
  rw [LtbCt0Witness.seeReset_stK, LtbCt0Witness.regs_stK]; decide +kernel

/-- Word 0's 16 bytes at `stK k` (VA `0x48`): `lo0 k`, then zeros. -/
theorem view0K : LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn
    (seeReset (stK k)).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F)
    (lo0 k) 0 (seeReset (stK k)) := by
  rw [va0K, LtbCt0Witness.seeReset_stK]
  have key : ∀ i < 16, (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
    decide
  have hb : ∀ i < 16, LtbCt0Witness.secByte k (0x48 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 (lo0 k) 0).extractLsb' (8 * i) 8 := by
    cases k <;> decide +kernel
  refine ⟨LtbCt0Witness.readDescDisjoint_stK k, fun i hi => ?_, fun i hi => ?_, by decide⟩
  · rw [key i hi, LtbCt0Witness.readByte_stK k _ (by omega), hb i hi]
  · rw [key i hi]; exact LtbCt0Witness.normalLeaf_stK k _ (by omega)

/-- The line's site: word 0's LDP site with its pair `(lo0 k, 0)` (word 1's is not asked). -/
abbrev siteK : Nat → State → Prop := fun j u =>
  j = 0 → siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F (lo0 k) 0 u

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


/-- `S3HypFullG` at the entry (the real-free half of `start_of_entry`). -/
theorem hypK : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory (seeReset (stK k)) c acc := by
  have N := next0K k
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset (stK k)) hoa
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn (osK k).memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357
    (fun h => absurd h (by rw [ls64K]; decide)) (fun _ _ h => h)
  have run := runK k
  exact ⟨c, acc, OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG
    ⟨chipK k, osK k, hW, ⟨run.el0, run.aarch64, run.seeClean, run.noTx, hacc, tr, res,
      run.hnoReset, run.hnoIllegal⟩⟩⟩

theorem slK : siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F (lo0 k) 0
    (seeReset (stK k)) := by
  obtain ⟨c, acc, H⟩ := hypK k
  exact LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    cclF s4F x0F (lo0 k) 0 _ H (btypeK k) (view0K k)

theorem hav0K : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory (rebuildAvoid ++ btLocs)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav0RK : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0K

/-- **The line invariant at index 0 at `stK k`.** -/
theorem invK {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord (siteK k) regs1 0 (stK k) :=
  ⟨by show (stK k).regs.gpr = regsK.gpr; rw [LtbCt0Witness.regs_stK],
    LineCert.readyInit I0 hI0 _ _ _ (stK k) (chipK k) (osK k) (runK k) (cfgScopeK k) (emuK k)
      (userPK k) (fun h => absurd h (by rw [ls64K]; decide)) (fun _ _ h => h) word0 (next0K k)
      (fun _ _ _ _ _ => slK k) (btypeK k) (btnK k)⟩

theorem hnrK : ∀ j, j < 1 →
    NonRaiserWord (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord j) = true := by
  intro j hj; obtain rfl : j = 0 := by omega
  decide +kernel

theorem harmK {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ j, j < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory u c0 acc →
      siteK k j u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.FormInventory.fullInventory u
        (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord j) := by
  intro j hj u c0 acc H hs
  obtain rfl : j = 0 := by omega
  exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (lo0 k) 0 (hs rfl)

/-- **A user cycle at `stK k`** (progress at the one-word line). -/
theorem cycK {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t :=
  LineCert.progress I0 hI0 _ _ 1 (siteK k) regs1 0x80#64 0#64
    (fun t => t.regs._PC = 0#64) hout1 (harmK k)
    hnrK 0x80#64 (stK k) ⟨0, by decide, by decide⟩ (pcK k)
    (Or.inl ⟨0, by decide, by decide, invK k⟩) (quietK k)

/-- The LDP cycle at `stK k` moves the PC to `0x84`. -/
theorem pc1K {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t) :
    t.regs._PC = (stK k).regs._PC + 4#64 :=
  (LineCert.ldpStep I0 hI0 _ _ (siteK k) cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F (lo0 k) 0 (stK k) t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h rfl) (invK k).2 hc).1

/-- **The LDP cycle's low-half read frame** (`SvebM1b.ldp_gprR` at word 0). -/
theorem frameK {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset (stK k)) x := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := invK k (real := real)
  have hend := IsaWitness.Release.Export.SvebM1b.kit_hend_of
    (w := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) H hcs hWR hRS hc.1
  obtain ⟨c, acc', sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ (siteK k) 0 (stK k) (invK k).2
  have hcfg := cfg_of_seeAgree (next_agree B (hav0RK) hc)
  have sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset (stK k)) := by
    rw [LtbCt0Witness.seeReset_stK]; exact LtbCt0Witness.readDescDisjoint_stK k
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I0 hI0 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) H hc hel _ hf
    (by decide +kernel) x0F (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) (lo0 k) 0 (hsite rfl) hend sep hcfg
  exact hfr

theorem lo55K (i : Nat) (hi : i < 0x180) : (BitVec.ofNat 64 i).getLsbD 55 = false := by
  have h : i % 2 ^ 64 < 2 ^ 55 := by omega
  show (BitVec.ofNat 64 i).toNat.testBit 55 = false
  rw [BitVec.toNat_ofNat]; exact Nat.testBit_lt_two_pow h


/-- **Word 1's facts after the LDP cycle**: the bit-55 half, the code at `0x84` and the fetch
walk's descriptor reads backed. -/
theorem after0K {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t) :
    (seeReset t).regs._PC.getLsbD 55 = (seeReset (stK k)).regs._PC.getLsbD 55 ∧
    CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC (cb 4) (cb 5) (cb 6) (cb 7) ∧
    (∀ c, Translate.cfgAt (seeReset (stK k)) (seeReset (stK k)).regs._PC = some c →
      ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess (seeReset t).regs._PC).reads, ∀ i < 8,
        ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) := by
  have hp := pc1K k t hc
  have hpt : (seeReset t).regs._PC = BitVec.ofNat 64 0x84 := by
    show t.regs._PC = _; rw [hp, pcK] <;> decide
  have hps : (seeReset (stK k)).regs._PC = BitVec.ofNat 64 0x80 := by
    rw [LtbCt0Witness.seeReset_stK, pcK] <;> decide
  have hr : (seeReset t).regs._PC.getLsbD 55 = (seeReset (stK k)).regs._PC.getLsbD 55 := by
    rw [hpt, hps, lo55K _ (by omega), lo55K _ (by omega)]
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ (siteK k) 0 (stK k) (invK k).2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B (hav0RK) hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have fr := frameK k t hc
  have rd : ∀ i, 0x80 ≤ i → i < 0x180 →
      Translate.el0ReadByte? (seeReset t) (BitVec.ofNat 64 i) =
        some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) := by
    intro i h0 hi
    rw [el0_seeReset, fr _ (lo55K i hi), LtbCt0Witness.seeReset_stK]
    exact (LtbCt0Witness.codeByte_stK k i h0 hi).1
  have fp : ∀ i, 0x80 ≤ i → i < 0x180 →
      (Translate.el0FetchPA? (seeReset t) (BitVec.ofNat 64 i)).isSome := by
    intro i h0 hi
    have h : (Translate.el0FetchPA? (seeReset (stK k)) (BitVec.ofNat 64 i)).isSome := by
      rw [LtbCt0Witness.seeReset_stK]; exact (LtbCt0Witness.codeByte_stK k i h0 hi).2
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t1 c1 h)
  refine ⟨hr, ?_, ?_⟩
  · unfold CodeFetchView.CodeAtPC
    rw [hpt]
    have e1 : BitVec.ofNat 64 0x84 + 1 = BitVec.ofNat 64 0x85 := by decide
    have e2 : BitVec.ofNat 64 0x84 + 2 = BitVec.ofNat 64 0x86 := by decide
    have e3 : BitVec.ofNat 64 0x84 + 3 = BitVec.ofNat 64 0x87 := by decide
    rw [e1, e2, e3]
    exact ⟨rd 0x84 (by omega) (by omega), rd 0x85 (by omega) (by omega),
      rd 0x86 (by omega) (by omega), rd 0x87 (by omega) (by omega),
      fp 0x84 (by omega) (by omega), fp 0x85 (by omega) (by omega),
      fp 0x86 (by omega) (by omega), fp 0x87 (by omega) (by omega)⟩
  · intro c' hc' a ha i hi
    have hcs : Translate.cfgAt (seeReset (stK k)) (seeReset t).regs._PC = some c' := by
      rw [CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf (seeReset (stK k)) _
        (seeReset (stK k)).regs._PC hr]
      exact hc'
    have hcx : Translate.cfgAt sX (seeReset t).regs._PC = some c' := (c1 _).trans hcs
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hcx,
      IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hcs] at ha
    rw [LtbCt0Witness.seeReset_stK] at hcs ha
    obtain ⟨h1, h2⟩ := LtbCt0Witness.readsBacked_stK k _ c' hcs _ a ha i hi
    have h1' : ((seeReset (stK k)).mem.get? (a + i)).isSome := by
      rw [LtbCt0Witness.seeReset_stK]; exact h1
    exact ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t2 _
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t1 _ h1'), h2⟩

/-- **Word 1's `NextWordFacts` after the LDP cycle** (`LineCert.nextWordFacts_of`). -/
theorem nextK {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t) :
    NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t)
      (cb 4) (cb 5) (cb 6) (cb 7) :=
  let ⟨hr, hcode, hdesc⟩ := after0K k t hc
  LineCert.nextWordFacts_of I0 hI0 _ _ (siteK k) (fun _ _ h => h) 0 (stK k) t (invK k).2 hav0K hc
    (pc1K k t hc) static1 word1 hr hcode hdesc


/-- **The S3 start of word 1 after the LDP cycle at `stK k`** (`LineCert.rebuild_of_next` on the
two-word line `[LDP, LDP]`). -/
theorem ready1K {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory (stK k) t) :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord (siteK k) 1 (seeReset t) :=
  LineCert.rebuild_of_next I0 hI0 _ _ (siteK k) 2 (fun j s => j = 0 ∧ s = stK k)
    (fun j s ⟨hj, hs⟩ => by subst hj hs; exact (invK k).2)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hav0K)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    decide +kernel)
    (fun j s t _ ⟨hj, hs⟩ hct => by
      subst hj hs; exact ⟨cb 4, cb 5, cb 6, cb 7, word1, nextK k t hct⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.succ_ne_zero _))
    0 (stK k) t (by decide) ⟨rfl, rfl⟩ hc

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
