/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorEntry
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoin
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav
public import CertiFFI.Card.Rules.Release.Export.LineCert.Line

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false

attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open
attribute [local instance] modelFacts_Model_Regime modelFacts_Model_SimdAccess
attribute [local instance] arch_ArchFacts_Open_Translate_IgpCongr

open IsaWitness.Release.Export.CardNoRetry CertiFFI.Card.Rules.Std.Cycle

open CalleeSummary SvebM1b
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
variable {lb pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {img : Image} {s : State}

@[expose] def Running (base a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g : Rs)
    (k : Nat) (u : State) : Prop :=
  Inv I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g k u ∧
  XView base g.x0 g.x1 a0 a1 a2 a3 b0 b1 b2 b3 u

variable {base : BitVec 64} {g : Rs} {u t : State} {k : Nat}

theorem running_start
    (hyp : Hyp I0 hI0 Rat Words.invNoLs64 (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s) :
    Running (img.start lb) a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) 0 s := by
  obtain ⟨inv, view⟩ := entryLine hyp.2.1 hyp.1
  have x0 : (track s.regs.gpr).x0 = pa := hyp.2.1.1.x0
  have x1 : (track s.regs.gpr).x1 = pb := hyp.2.1.1.x1
  exact ⟨inv, by rwa [x0, x1]⟩

theorem avoids (hk : k < 35) :
    FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) := by
  by_cases h : k + 1 < 35
  · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k h))
  · have : k = 34 := by omega
    subst k
    exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret

theorem quiet_step (hk : k < 35)
    (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g k u)
    (step : UserCycle Rat Words.invNoLs64 u t) (q : QuietPend u.regs) : QuietPend t.regs := by
  obtain ⟨_, _, _, start⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 k u line.1.2
  have agree := next_agree start (avoids hk) step
  obtain ⟨c, _, h, _⟩ := line.1.2
  have cfg : Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c := by
    rcases h.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact hs.cfg
  obtain ⟨_, hcr, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg agree
  have eq : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hcr
  refine ⟨?_, by rw [eq]; exact q.2⟩
  rcases CT0WF.instrCycle_gicPendingMono step with clear | same
  · exact clear
  · rw [same]; exact q.1

theorem line_step (outside : ¬ InLine base 35 g.x30) (low : g.x30.toNat < 2 ^ 55)
    (hk : k < 35) (pc : u.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g k u)
    (step : UserCycle Rat Words.invNoLs64 u t) :
    (k + 1 < 35 → t.regs._PC = base + BitVec.ofNat 64 (4 * (k+1)) ∧
      Running base a0 a1 a2 a3 b0 b1 b2 b3 g (k+1) t) ∧
    (k = 34 → Final a0 a1 a2 a3 b0 b1 b2 b3 g t) := by
  have safe := card_stepSafeW I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
    CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
    (CT0WF.canon_drawsSafe I0 hI0 Rat) a0 a1 a2 a3 b0 b1 b2 b3 base g outside low
    (fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj))
    words_noEret Words.invNoLs64_of_full
  obtain ⟨atNext, rank⟩ := safe _ u t ⟨k, hk, rfl⟩ pc (.inl ⟨k, hk, rfl, line⟩) step
  constructor
  · intro more
    obtain ⟨hp, _⟩ := bodyAll I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
      CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
      (CT0WF.canon_drawsSafe I0 hI0 Rat) a0 a1 a2 a3 b0 b1 b2 b3 g k more u t line.1 step
    have next : t.regs._PC = base + BitVec.ofNat 64 (4 * (k+1)) := hp.trans (pc_next _ _ k pc)
    refine ⟨next, ?_⟩
    rcases atNext with ⟨j, hj, pos, run⟩ | ⟨ret, _⟩
    · have eq := CT0Run.idx_inj more hj (next.symm.trans pos)
      subst j
      exact run
    · exact absurd ⟨_, more, ret.symm.trans next⟩ outside
  · rintro rfl
    rcases rank with ret | ⟨⟨j, hj, pos⟩, dec⟩
    · rcases atNext with ⟨j, hj, pos, _⟩ | ⟨_, done⟩
      · exact absurd ⟨_, hj, ret.symm.trans pos⟩ outside
      · exact done
    · unfold lineRank at dec
      rw [pos, idx_of (n := 35) (by decide) hj,
        idx_of (n := 35) (by decide) (by decide : 34 < 35)] at dec
      omega

section
variable (hyp : Hyp I0 hI0 Rat Words.invNoLs64 (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s)
include hyp

/-- The state at each strict prefix retains both operand spans, code
and readiness at that exact index. -/
theorem prefix_at {m : Nat} (lt : m < 35) (run : RunG (UserCycle Rat Words.invNoLs64) m s t) :
    t.regs._PC = img.start lb + BitVec.ofNat 64 (4*m) ∧
    Running (img.start lb) a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) m t ∧
    QuietPend t.regs := by
  induction m generalizing t with
  | zero =>
    cases run
    exact ⟨by simpa using (show s.regs._PC = img.start lb from hyp.1), running_start hyp, hyp.2.2.2.1⟩
  | succ m ih =>
    obtain ⟨u, before, step⟩ := LineCert.runG_unsnoc run
    obtain ⟨pc, line, quiet⟩ := ih (by omega) before
    have hk : m < 35 := by omega
    obtain ⟨pos, next⟩ := (line_step hyp.2.1.1.retLine hyp.2.1.1.retLow hk pc line step).1 lt
    exact ⟨pos, next, quiet_step hk line step quiet⟩

theorem final_at (run : RunG (UserCycle Rat Words.invNoLs64) 35 s t) :
    Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) t ∧ QuietPend t.regs := by
  obtain ⟨u, before, step⟩ := LineCert.runG_unsnoc run
  obtain ⟨pc, line, quiet⟩ := prefix_at hyp (by decide) before
  exact ⟨(line_step hyp.2.1.1.retLine hyp.2.1.1.retLow (by decide) pc line step).2 rfl,
    quiet_step (by decide) line step quiet⟩

theorem run_exists (m : Nat) (le : m ≤ 35) : ∃ u, RunG (UserCycle Rat Words.invNoLs64) m s u := by
  induction m with
  | zero => exact ⟨s, .zero _⟩
  | succ m ih =>
    have hk : m < 35 := le
    obtain ⟨u, before⟩ := ih (by omega)
    obtain ⟨pc, line, quiet⟩ := prefix_at hyp hk before
    let g := track s.regs.gpr
    obtain ⟨v, step⟩ := Progress.progress I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g
      (img.start lb) g.x30 (Final a0 a1 a2 a3 b0 b1 b2 b3 g) CT0WF.s4_fetchInstr
      hyp.2.1.1.retLine _ u ⟨m, hk, rfl⟩ pc (.inl ⟨m, hk, rfl, line.1⟩) quiet
    exact ⟨v, LineCert.runG_snoc before step⟩

end

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
