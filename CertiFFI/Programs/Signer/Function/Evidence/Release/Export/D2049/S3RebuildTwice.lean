/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3

/-!
# `Release.Export.D2049.S3RebuildTwice`: two real user cycles on the CT0 line

Joint witnesses (D2189) for `S3Rebuild.s3Rebuild_chain`, `S3Rebuild.s3Rebuild_twice` and
`S3RebuildMem.s3RebuildFull_twice` at `LtbCt0Witness.stK true`: the card line `LDP, LDP, ORN`,
its first two words run as real user cycles. The first cycle and word 1's facts are re-derived
from `D2049.LineCertS3`'s proof (its helpers are private there).
-/

open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SvebM1b (btLocs cfg_of_seeAgree el0_seeReset formAvoidsOkPL_mem ldp_gprR next_btypeNext next_btype_s3)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.LineCert (siteReg siteRet siteBl siteLdp LdpView Ready)
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.S3RebuildTwice
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000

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

private theorem hyp0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s0) c acc := by
  have N := next0
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset s0) hoa
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn os_s0.memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357 (fun h => absurd h (by rw [ls64_s0]; decide))
    (fun _ _ h => h)
  have run := run_s0
  exact ⟨c, acc, OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG
    ⟨chip_s0, os_s0, hW, ⟨run.el0, run.aarch64, run.seeClean, run.noTx, hacc, tr, res,
      run.hnoReset, run.hnoIllegal⟩⟩⟩

private theorem sl0 : siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0
    (seeReset s0) := by
  obtain ⟨c, acc, H⟩ := hyp0
  exact LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    cclF s4F x0F 0 0 _ H
    btype_s0 view0

private theorem harm0 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory u c0 acc →
      siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.FormInventory.fullInventory u
        (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord k) := by
  intro k hk u c0 acc H hs
  obtain rfl : k = 0 := by omega
  exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 hs

private theorem hav0 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory (rebuildAvoid ++ btLocs)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem inv0 {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site1 regs1 0 s0 :=
  ⟨by show s0.regs.gpr = regsK.gpr; rw [LtbCt0Witness.regs_stK],
    LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
      (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
      (fun _ _ _ _ => sl0) btype_s0 btn_s0⟩

private theorem hnr1 : ∀ k, k < 1 →
    NonRaiserWord (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord k) = true := by
  intro k hk; obtain rfl : k = 0 := by omega
  decide +kernel

private theorem cyc0 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t :=
  LineCert.progress I0 hI0 _ _ 1 site1 regs1 0x80#64 0#64
    (fun t => t.regs._PC = 0#64) hout1 harm0 hnr1
    0x80#64 s0 ⟨0, by decide, by decide⟩ pc_s0 (Or.inl ⟨0, by decide, by decide, inv0⟩) quiet0

private theorem keep1 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k u t, k < 1 → u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site1 regs1 k u →
      UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory u t →
      QuietPend u.regs → QuietPend t.regs := by
  intro k u t hk _ hIu hc hq
  obtain rfl : k = 0 := by omega
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 u hIu.2
  have hag := next_agree B
    (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0) hc
  obtain ⟨c0, acc0, H, -⟩ := hIu.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, by rw [hh]; exact hq2⟩
  rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq1

private theorem hav0R : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0

private theorem pc1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    t.regs._PC = s0.regs._PC + 4#64 :=
  (LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s0 t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) inv0.2 hc).1

private theorem frame0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s0) x := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := inv0 (real := real)
  have hend := IsaWitness.Release.Export.SvebM1b.kit_hend_of
    (w := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) H hcs hWR hRS hc.1
  obtain ⟨c, acc', sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  have hcfg := cfg_of_seeAgree (next_agree B hav0R hc)
  have sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
    rw [seeReset_s0]; exact LtbCt0Witness.readDescDisjoint_stK true
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I0 hI0 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) H hc hel _ hf
    (by decide +kernel) x0F (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) 0 0 hsite hend sep hcfg
  exact hfr

private theorem lo55 (i : Nat) (hi : i < 0x180) : (BitVec.ofNat 64 i).getLsbD 55 = false := by
  have h : i % 2 ^ 64 < 2 ^ 55 := by omega
  show (BitVec.ofNat 64 i).toNat.testBit 55 = false
  rw [BitVec.toNat_ofNat]; exact Nat.testBit_lt_two_pow h

private theorem after0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    (seeReset t).regs._PC.getLsbD 55 = (seeReset s0).regs._PC.getLsbD 55 ∧
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC (cb 4) (cb 5) (cb 6) (cb 7) ∧
    (∀ c, Translate.cfgAt (seeReset s0) (seeReset s0).regs._PC = some c →
      ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess (seeReset t).regs._PC).reads, ∀ i < 8,
        ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) := by
  have hp := pc1 t hc
  have hpt : (seeReset t).regs._PC = BitVec.ofNat 64 0x84 := by
    show t.regs._PC = _; rw [hp, pc_s0] <;> decide
  have hps : (seeReset s0).regs._PC = BitVec.ofNat 64 0x80 := by
    rw [seeReset_s0, pc_s0] <;> decide
  have hr : (seeReset t).regs._PC.getLsbD 55 = (seeReset s0).regs._PC.getLsbD 55 := by
    rw [hpt, hps, lo55 _ (by omega), lo55 _ (by omega)]
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav0R hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have fr := frame0 t hc
  have rd : ∀ i, 0x80 ≤ i → i < 0x180 →
      Translate.el0ReadByte? (seeReset t) (BitVec.ofNat 64 i) =
        some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) := by
    intro i h0 hi
    rw [el0_seeReset, fr _ (lo55 i hi), seeReset_s0]
    exact (LtbCt0Witness.codeByte_stK true i h0 hi).1
  have fp : ∀ i, 0x80 ≤ i → i < 0x180 →
      (Translate.el0FetchPA? (seeReset t) (BitVec.ofNat 64 i)).isSome := by
    intro i h0 hi
    have h : (Translate.el0FetchPA? (seeReset s0) (BitVec.ofNat 64 i)).isSome := by
      rw [seeReset_s0]; exact (LtbCt0Witness.codeByte_stK true i h0 hi).2
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t1 c1 h)
  refine ⟨hr, ?_, ?_⟩
  · unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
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
    have hcs : Translate.cfgAt (seeReset s0) (seeReset t).regs._PC = some c' := by
      rw [CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf (seeReset s0) _
        (seeReset s0).regs._PC hr]
      exact hc'
    have hcx : Translate.cfgAt sX (seeReset t).regs._PC = some c' := (c1 _).trans hcs
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hcx,
      IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hcs] at ha
    rw [seeReset_s0] at hcs ha
    obtain ⟨h1, h2⟩ := LtbCt0Witness.readsBacked_stK true _ c' hcs _ a ha i hi
    have h1' : ((seeReset s0).mem.get? (a + i)).isSome := by rw [seeReset_s0]; exact h1
    exact ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t2 _
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t1 _ h1'), h2⟩

private theorem next1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t)
      (cb 4) (cb 5) (cb 6) (cb 7) :=
  let ⟨hr, hcode, hdesc⟩ := after0 t hc
  LineCert.nextWordFacts_of I0 hI0 _ _ site1 (fun _ _ h => h) 0 s0 t inv0.2 hav0 hc (pc1 t hc)
    static1 word1 hr hcode hdesc

private theorem view1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x1F.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1F) 1 0 (seeReset t) := by
  have hg := (LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s0 t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) inv0.2 hc).2
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x1F.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1F = 0x8#64 := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [show (seeReset t).regs.gpr = t.regs.gpr from rfl, hg, LtbCt0Witness.regs_stK]
    decide +kernel
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav0R hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have fr := frame0 t hc
  have key : ∀ i < 16, (0x8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x8 + i) := by
    decide
  have hb : ∀ i < 16, LtbCt0Witness.secByte true (0x8 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 1 0).extractLsb' (8 * i) 8 := by decide +kernel
  have sep0 : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
    rw [seeReset_s0]; exact LtbCt0Witness.readDescDisjoint_stK true
  rw [hva]
  refine ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t2 c2'
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t1 c1 sep0),
    fun i hi => ?_, fun i hi => ?_, by decide⟩
  · rw [key i hi, el0_seeReset, fr _ (lo55 _ (by omega)), seeReset_s0,
      LtbCt0Witness.readByte_stK true _ (by omega), hb i hi]
  · rw [key i hi]
    have hn : IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s0)
        (BitVec.ofNat 64 (0x8 + i)) := by
      rw [seeReset_s0]; exact LtbCt0Witness.normalLeaf_stK true _ (by omega)
    exact IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t1 c1 hn)

private theorem site1At {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real IsaWitness.Release.Export.FormInventory.fullInventory t c acc
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) x1F 1 0 (seeReset t) :=
  LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    cclF s4F x1F 1 0 _ B.H hbt (view1 t hc)

private theorem ready2 {real : Type} [SailReal real] [SailReal.Laws real] :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site2 0 (seeReset s0) :=
  LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
    (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
    (fun _ _ _ _ => ⟨fun _ => sl0, fun h => absurd h (by decide)⟩) btype_s0 btn_s0

/-- Word 1 avoids the rebuild locations (decided, as `hav0`). -/
private theorem hav1R : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
    (ls' := btLocs)
    (formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- After the first LDP cycle: the rebuilt `Start` at `t` for word 1, and `Ready 1` there. -/
private theorem start1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.FormInventory.fullInventory t c acc
        (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 4) (cb 5) (cb 6) (cb 7)) sF ∧
      Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site2 1 (seeReset t) := by
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  have N := next1 t hc
  obtain ⟨c', acc', sF', B'⟩ :=
    CertiFFI.Card.Rules.Release.Export.S3RebuildMem.s3RebuildFull B hav0R hc N
  have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 :=
    (next_btype_s3 B hav0 (by decide +kernel) hc).trans btn_s0
  have hsite := site1At t hc (word1 ▸ B') hbt
  exact ⟨c', acc', sF', B', LineCert.ready_of_start I0 hI0 _ _ site2 1 t B' word1 N
    ⟨fun h => absurd h (by decide), fun _ => hsite⟩ (next_btypeNext hc) hbt⟩

/-- **The second user cycle** (word 1, `LDP x9, x10, [x0, #8]`) after the first. -/
private theorem cyc1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    ∃ t', UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory t t' := by
  obtain ⟨-, -, -, -, R⟩ := start1 t hc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := R
  have hIn : Translate.InScope (seeReset t) (seeReset t).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset t) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  have hq : QuietPend t.regs :=
    keep1 0 s0 t (by decide) (by rw [pc_s0]; decide) inv0 hc quiet0
  have harm : FormRunOkAt real IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t)
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) :=
    LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x1F
      (by decide +kernel) (by decide) (by decide +kernel) (by decide) 1 0 (hsite.2 rfl)
  exact IsaWitness.Release.Export.CardNoRetryG.progress_of_codeG I0 hI0 H hcs hWR hRS hq
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) hw sc harm (by decide +kernel)

/-- **D2189 joint witness of `S3Rebuild.s3Rebuild_chain`**: the first two words of the CT0 line
at `stK true` (`LDP x8, x11, [x1]`, then `LDP x9, x10, [x0, #8]`), both real user cycles. -/
theorem s3Rebuild_chain_witness : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t t' : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State) (b0 b1 b2 b3 : BitVec 8),
      Start real inv s c acc w sF ∧ FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧
      UserCycle real inv s t ∧ DataMemoryBacked (seeReset t) ∧
      NextWordFacts inv (seeReset t) b0 b1 b2 b3 ∧
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3) ∧
      UserCycle real inv t t' := fun {real} _ _ => by
  obtain ⟨t, hc⟩ := cyc0 (real := real)
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨c', acc', sF', B', -⟩ := start1 t hc
  obtain ⟨t', hc'⟩ := cyc1 t hc
  exact ⟨_, s0, t, t', c, acc, _, sF, cb 4, cb 5, cb 6, cb 7, B, hav0R, hc, B'.H.hdataBacked,
    next1 t hc, word1 ▸ hav1R, hc'⟩

/-- Word 1 avoids the rebuild and BTI locations (decided, as `hav0`). -/
private theorem hav1 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory (rebuildAvoid ++ btLocs)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- After the first cycle: the code page reads as at `stK true` (low half). -/
private theorem rd0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    ∀ i, 0x80 ≤ i → i < 0x180 →
      Translate.el0ReadByte? (seeReset t) (BitVec.ofNat 64 i) =
        some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) := by
  intro i h0 hi
  rw [el0_seeReset, frame0 t hc _ (lo55 i hi), seeReset_s0]
  exact (LtbCt0Witness.codeByte_stK true i h0 hi).1

/-- After the first cycle: the configuration is `stK true`'s, and the code page fetchable. -/
private theorem cf0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    (∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt (seeReset s0) va) ∧
    (∀ i, 0x80 ≤ i → i < 0x180 →
      (Translate.el0FetchPA? (seeReset t) (BitVec.ofNat 64 i)).isSome) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) ∧
    (∀ va c, Translate.cfgAt (seeReset s0) va = some c →
      ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess va).reads, ∀ i < 8,
        ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) := by
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav0R hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have sep0 : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
    rw [seeReset_s0]; exact LtbCt0Witness.readDescDisjoint_stK true
  refine ⟨fun va => (c2' va).trans (c1 va), fun i h0 hi => ?_,
    CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t2 c2'
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t1 c1 sep0),
    fun va c' hcs a ha i hi => ?_⟩
  · have h : (Translate.el0FetchPA? (seeReset s0) (BitVec.ofNat 64 i)).isSome := by
      rw [seeReset_s0]; exact (LtbCt0Witness.codeByte_stK true i h0 hi).2
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t1 c1 h)
  · have hcx : Translate.cfgAt sX va = some c' := (c1 _).trans hcs
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hcx,
      IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hcs] at ha
    rw [seeReset_s0] at hcs ha
    obtain ⟨h1, h2⟩ := LtbCt0Witness.readsBacked_stK true _ c' hcs _ a ha i hi
    have h1' : ((seeReset s0).mem.get? (a + i)).isSome := by rw [seeReset_s0]; exact h1
    exact ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t2 _
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t1 _ h1'), h2⟩

/-- The second cycle moves the PC on by 4. -/
private theorem pc2 {real : Type} [SailReal real] [SailReal.Laws real] (t t' : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t)
    (hc' : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory t t') :
    t'.regs._PC = t.regs._PC + 4#64 :=
  (LineCert.ldpStep I0 hI0 _ _ site2 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 1 x1F 1 0 t t'
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h.2 rfl)
    (start1 t hc).choose_spec.choose_spec.choose_spec.2 hc').1

/-- **The second LDP cycle's low-half read frame** (`SvebM1b.ldp_gprR` at word 1). -/
private theorem frame1 {real : Type} [SailReal real] [SailReal.Laws real] (t t' : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t)
    (hc' : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory t t') :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t' x = Translate.el0ReadByte? (seeReset t) x := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c1, acc1, sF1, B1, R1⟩ := start1 t hc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := R1
  have hend := IsaWitness.Release.Export.SvebM1b.kit_hend_of
    (w := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) H hcs hWR hRS hc'.1
  have hcfg := cfg_of_seeAgree (next_agree B1 (word1 ▸ hav1R) hc')
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I0 hI0 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) H hc' hel _ hf
    (by decide +kernel) x1F (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) 1 0 (hsite.2 rfl) hend (cf0 t hc).2.2.1 hcfg
  exact hfr

theorem word2 : IsaWitness.Release.Export.CodeFetchView.codeWord (cb 8) (cb 9) (cb 10) (cb 11) =
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2 := by decide +kernel

private theorem noLs64_2 : ∀ f ∈ ls64Forms,
    matchesForm f (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2) = false := by decide +kernel

/-- Word 2 (`ORN`) meets the static word facts. -/
private theorem static2 :
    LineCert.WordStatic (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2) := by
  have hm : (classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2)).map (fun k =>
      (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome) = some true := by
    decide +kernel
  have ha : (classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2)).all (fun f0 =>
      (classifyFormAbove f0.seeIndex (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2)).all
        fun f => (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome) = true := by
    decide +kernel
  have hcls : ∃ k, classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2) = some k ∧
      (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome := by
    cases h : classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2) with
    | none => rw [h] at hm; cases hm
    | some k => rw [h] at hm; exact ⟨k, rfl, by simpa using hm⟩
  refine ⟨hcls, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun e => ?_, fun e => ?_⟩,
    fun f0 f h0 h1 => ?_, fun f h => ?_, fun see f h => ?_⟩
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2 &&& 0xfff00000#32 ==
      0xd5300000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 2 &&& 0xfff00000#32 ==
      0xd5100000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · rw [h0] at ha
    simp only [Option.all_some, h1] at ha
    exact ha
  · intro hm
    have hmatch := List.find?_some h
    rw [noLs64_2 f hm] at hmatch
    cases hmatch
  · intro hm
    have hmatch := List.find?_some h
    rw [noLs64_2 f hm, Bool.and_false] at hmatch
    cases hmatch

/-- **Word 2's `NextWordFacts` after the second cycle.** -/
private theorem next2 {real : Type} [SailReal real] [SailReal.Laws real] (t t' : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t)
    (hc' : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory t t') :
    NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t')
      (cb 8) (cb 9) (cb 10) (cb 11) := by
  obtain ⟨c1, acc1, sF1, B1, R1⟩ := start1 t hc
  obtain ⟨cfgE, fpT, -, descT⟩ := cf0 t hc
  have hp1 := pc1 t hc
  have hp2 := pc2 t t' hc hc'
  have hpt : (seeReset t).regs._PC = BitVec.ofNat 64 0x84 := by
    show t.regs._PC = _; rw [hp1, pc_s0] <;> decide
  have hpt' : (seeReset t').regs._PC = BitVec.ofNat 64 0x88 := by
    show t'.regs._PC = _; rw [hp2, hp1, pc_s0] <;> decide
  have hr : (seeReset t').regs._PC.getLsbD 55 = (seeReset t).regs._PC.getLsbD 55 := by
    rw [hpt, hpt', lo55 _ (by omega), lo55 _ (by omega)]
  obtain ⟨sY, u1, d1, u2, d2⟩ :=
    IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B1 (word1 ▸ hav1R) hc'
  have d2' : ∀ va, Translate.cfgAt (seeReset t') va = Translate.cfgAt sY va :=
    fun va => (d2 va).trans (d1 va).symm
  have fr := frame1 t t' hc hc'
  have rd : ∀ i, 0x80 ≤ i → i < 0x180 →
      Translate.el0ReadByte? (seeReset t') (BitVec.ofNat 64 i) =
        some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) := by
    intro i h0 hi
    rw [el0_seeReset, fr _ (lo55 i hi)]
    exact rd0 t hc i h0 hi
  have fp : ∀ i, 0x80 ≤ i → i < 0x180 →
      (Translate.el0FetchPA? (seeReset t') (BitVec.ofNat 64 i)).isSome := fun i h0 hi =>
    IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken u2 d2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken u1 d1 (fpT i h0 hi))
  have hcode : IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t') (seeReset t').regs._PC
      (cb 8) (cb 9) (cb 10) (cb 11) := by
    unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
    rw [hpt']
    have e1 : BitVec.ofNat 64 0x88 + 1 = BitVec.ofNat 64 0x89 := by decide
    have e2 : BitVec.ofNat 64 0x88 + 2 = BitVec.ofNat 64 0x8a := by decide
    have e3 : BitVec.ofNat 64 0x88 + 3 = BitVec.ofNat 64 0x8b := by decide
    rw [e1, e2, e3]
    exact ⟨rd 0x88 (by omega) (by omega), rd 0x89 (by omega) (by omega),
      rd 0x8a (by omega) (by omega), rd 0x8b (by omega) (by omega),
      fp 0x88 (by omega) (by omega), fp 0x89 (by omega) (by omega),
      fp 0x8a (by omega) (by omega), fp 0x8b (by omega) (by omega)⟩
  refine LineCert.nextWordFacts_of I0 hI0 _ _ site2 (fun _ _ h => h) 1 t t' R1 hav1 hc' hp2
    static2 word2 hr hcode ?_
  intro c' hc0 a ha i hi
  have hcsT : Translate.cfgAt (seeReset t) (seeReset t').regs._PC = some c' := by
    rw [CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf (seeReset t) _
      (seeReset t).regs._PC hr]
    exact hc0
  have hcx : Translate.cfgAt sY (seeReset t').regs._PC = some c' := (d1 _).trans hcsT
  rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken u2 hcx,
    IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken u1 hcsT] at ha
  obtain ⟨h1, h2⟩ := descT _ c' ((cfgE _).symm.trans hcsT) a ha i hi
  exact ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken u2 _
    (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken u1 _ h1), h2⟩

/-- **D2189 joint witness of `S3Rebuild.s3Rebuild_twice`**: the first two words of the CT0 line
at `stK true` as real user cycles, then word 2 (`ORN`) at `0x88`. -/
theorem s3Rebuild_twice_witness : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t t' : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State) (b0 b1 b2 b3 e0 e1 e2 e3 : BitVec 8),
      Start real inv s c acc w sF ∧ FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧
      UserCycle real inv s t ∧ DataMemoryBacked (seeReset t) ∧
      NextWordFacts inv (seeReset t) b0 b1 b2 b3 ∧
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3) ∧
      UserCycle real inv t t' ∧ DataMemoryBacked (seeReset t') ∧
      NextWordFacts inv (seeReset t') e0 e1 e2 e3 := fun {real} _ _ => by
  obtain ⟨t, hc⟩ := cyc0 (real := real)
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨c', acc', sF', B', -⟩ := start1 t hc
  obtain ⟨t', hc'⟩ := cyc1 t hc
  have N2 := next2 t t' hc hc'
  obtain ⟨_, _, _, B2⟩ :=
    CertiFFI.Card.Rules.Release.Export.S3RebuildMem.s3RebuildFull B' (word1 ▸ hav1R) hc' N2
  exact ⟨_, s0, t, t', c, acc, _, sF, cb 4, cb 5, cb 6, cb 7, cb 8, cb 9, cb 10, cb 11, B, hav0R,
    hc, B'.H.hdataBacked, next1 t hc, word1 ▸ hav1R, hc', B2.H.hdataBacked, N2⟩

/-- **D2189 joint witness of `S3RebuildMem.s3RebuildFull_twice`**: as `s3Rebuild_twice_witness`. -/
theorem s3RebuildFull_twice_witness : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t t' : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State) (b0 b1 b2 b3 e0 e1 e2 e3 : BitVec 8),
      Start real inv s c acc w sF ∧ FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧
      UserCycle real inv s t ∧ NextWordFacts inv (seeReset t) b0 b1 b2 b3 ∧
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3) ∧
      UserCycle real inv t t' ∧ NextWordFacts inv (seeReset t') e0 e1 e2 e3 :=
  fun {real} _ _ =>
    let ⟨inv, s, t, t', c, acc, w, sF, b0, b1, b2, b3, e0, e1, e2, e3, B, ha, hc, _, N, ha', hc',
      _, N'⟩ := s3Rebuild_twice_witness (real := real)
    ⟨inv, s, t, t', c, acc, w, sF, b0, b1, b2, b3, e0, e1, e2, e3, B, ha, hc, N, ha', hc', N'⟩

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.S3RebuildTwice
