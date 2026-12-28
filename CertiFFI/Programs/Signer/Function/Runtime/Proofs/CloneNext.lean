/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneMov
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs calls_of_btiL formAvoidsOkPL_append_left next_btype_s3)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Clone
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl


open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State
open IsaWitness.Std.Regime
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.Export.CodeFetchView

theorem avoids :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ btLocs) (codeW 0) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private def noUpdChk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (Translate.translate cc byteP (Translate.accessOf aa true) (BitVec.ofNat 64 pc0)).alts.all (·.update.isNone)
  | _, _ => false

set_option maxHeartbeats 4000000 in
private theorem noUpdChecked : noUpdChk (cfgAt stP (BitVec.ofNat 64 pc0)) (ifetchAcc stP) = true := by
  decide +kernel

/-- The fetch walk at `stP`'s PC performs no access-flag/dirty update. -/
private theorem noUpd {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP stP.regs._PC = some c)
    (ha : ifetchAcc stP = some acc) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf stP) (Translate.accessOf acc true)
      stP.regs._PC).alts, alt.update = none := by
  have h := noUpdChecked
  rw [pc] at hc ⊢
  rw [hc, ha] at h
  rw [mem]
  intro alt hm
  simp only [noUpdChk, List.all_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (h alt hm)


theorem movMem {real : Type} [SailReal real] [SailReal.Laws real]
    {c : Cfg} {acc : AccessDescriptor} {f t : State}
    (B : Start real fullInventory stP c acc (codeW 0) f)
    (hc : UserCycle real fullInventory stP t) : t.mem = stP.mem := by
  obtain ⟨_, _, m, g, dr, reach, hm⟩ := step B hc
  have H := B.H
  rw [seeReset_stP] at H reach
  have hIn : InScope stP stP.regs._PC acc c := by cases H.tr <;> assumption
  obtain ⟨_, rf, fetch, mid⟩ := reach
  obtain ⟨_, cf, _, _, _, _, _, alt, member, _, _, _, _, _, hmf, _⟩ :=
    IsaWitness.Std.SveV1.fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) rf fetch
  obtain ⟨m', mid', _, hmm, _⟩ :=
    IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step g .__A64 (codeW 0) cf
  have e := (EStateM.Result.ok.inj (mid'.symm.trans mid)).2
  subst m'
  rw [hm, hmm, hmf, noUpd hIn.cfg H.hacc alt member]
  rfl

theorem svcCode {s : State} (hm : s.mem = stP.mem)
    (pc1 : s.regs._PC = stP.regs._PC + 4#64)
    (cfg : ∀ va, cfgAt s va = cfgAt stP va) :
    CodeAtPC s s.regs._PC (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) := by
  have read (i : Nat) (hi : i < 8) :
      el0ReadByte? s (BitVec.ofNat 64 (pc0 + i)) = some (pageByte i) ∧
      (el0FetchPA? s (BitVec.ofNat 64 (pc0 + i))).isSome := by
    have h := readByte i hi
    unfold el0ReadByte? el0FetchPA? at h ⊢
    rw [cfg, IsaWitness.Release.Export.Proof.Syndrome.memOf_eq_of_mem hm, hm]
    exact h
  have a := read 4 (by decide)
  have b := read 5 (by decide)
  have c := read 6 (by decide)
  have d := read 7 (by decide)
  rw [pc1, pc]
  exact ⟨a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2⟩

theorem second {real : Type} [SailReal real] [SailReal.Laws real]
    {c : Cfg} {acc : AccessDescriptor} {f t : State}
    (B : Start real fullInventory stP c acc (codeW 0) f)
    (hc : UserCycle real fullInventory stP t) :
    SvcHost (seeReset t) ∧ (seeReset t).regs.PSTATE.BTYPE = 0#2 ∧
    runVal (TranslationRegime EL0) (seeReset t) = some .Regime_EL20 ∧
    QuietPend (seeReset t).regs ∧
    NextWordFacts fullInventory (seeReset t) (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) := by
  have av := formAvoidsOkPL_append_left avoids
  have ag := next_agree B av hc
  have hIn : InScope (seeReset stP) (seeReset stP).regs._PC acc c := by cases B.H.tr <;> assumption
  have hcfg := hIn.cfg
  obtain ⟨reg, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hcfg ag
  have host : SvcHost (seeReset t) := by
    have e : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get stP.regs := hh
    unfold SvcHost
    rw [e]
    exact ⟨by decide +kernel, tge⟩
  have q : QuietPend (seeReset t).regs := by
    have e : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get stP.regs := hh
    refine ⟨?_, by rw [e]; exact quiet.2⟩
    rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
    · exact h
    · exact h.trans quiet.1
  have bt := next_btype_s3 B avoids (by decide +kernel) hc
  rw [seeReset_stP] at hcfg ag reg
  have hm : (seeReset t).mem = stP.mem := movMem (t := t) B hc
  have hp : (seeReset t).regs._PC = stP.regs._PC + 4#64 := (step B hc).1
  have cfg : ∀ va, cfgAt (seeReset t) va = cfgAt stP va := fun v => cfgAt_of_agree ag v
  have hoa : c.oaBits < 56 := by
    have h : (cfgAt stP stP.regs._PC).all (fun c => decide (c.oaBits < 56)) = true := by decide +kernel
    rw [hcfg] at h
    exact of_decide_eq_true h
  have scope := hcfg_next B av hc hoa (by rw [hp, seeReset_stP]; decide +kernel) (by
    intro a h i hi
    have cfg4 : cfgAt stP (stP.regs._PC + 4#64) = some c :=
      (SvebViewKeep.cfgAt_sameHalf stP _ _ (by decide +kernel)).trans hcfg
    rw [hp, IsaWitness.Release.Export.Proof.Syndrome.memOf_eq_of_mem hm] at h
    obtain ⟨l, hl, h1, h2, _⟩ := chain_reads (layout _ c cfg4) _ _ a h
    rw [hm]
    exact backed (a + i) (Or.inl (by unfold W11.tbM at h1 h2; omega)))
  refine ⟨host, bt.trans (by decide +kernel), reg.trans regime, q, scope,
    by rw [hp]; decide +kernel, svcCode hm hp cfg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨.svc_aarch64_instrs_system_exceptions_runtime_svc, by decide +kernel, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
  · intro f0 f h0 hab
    have cl : classifyForm (codeW 1) = some .svc_aarch64_instrs_system_exceptions_runtime_svc := by
      decide +kernel
    change classifyForm (codeW 1) = _ at h0
    rw [cl] at h0
    cases h0
    have above : (match classifyFormAbove Form.svc_aarch64_instrs_system_exceptions_runtime_svc.seeIndex
        (codeW 1) with | some g => (fullInventory g).isSome | none => true) = true := by decide +kernel
    change classifyFormAbove _ (codeW 1) = _ at hab
    rw [hab] at above
    exact above

end CertiFFI.Programs.Signer.Runtime.Clone
end
