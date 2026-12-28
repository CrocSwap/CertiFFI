/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.TestBranch
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiCases_shapeG hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open Forms.Branch

def cbnzSpec (x : CBNZ.Fields) : TestSpec :=
  ⟨x.sf, x.Rt, fun v => IsZero v == false, sign_extend (x.imm19 +++ 0#2) 64⟩

structure CbnzGuard (s : State) (w : BitVec 32) (x : CBNZ.Fields) : Prop where
  cf : classifyForm w = some CBNZ.form
  enc : CBNZ.encode x = w
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  low : (Compare.target x.imm19 s.regs).toNat < 2 ^ 55

structure CbnzPost (s t : State) (x : CBNZ.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = if IsZero (Compare.operand x.sf x.Rt.toNat s.regs) == false then
    Compare.target x.imm19 s.regs else s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem cbnz {s : State} {pc : BitVec 64} {w : BitVec 32} {x : CBNZ.Fields}
    (r : Ready s pc w) (g : CbnzGuard s w x) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ CbnzPost s t x := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := testArm (real := Rat) I₀ rfl (fun _ _ h => h)
    IsaWitness.Export.S4.s4_fetchInstr H w _ CBNZ.data rfl g.cf x g.enc (cbnzSpec x)
      (btiCases_shapeG CBNZ.exec _ [] x _ rfl Rat)
    (fun f m d hr => site _ m ⟨f, d, hr⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨hp, hg, _, m, ⟨_, _, reach⟩, hm⟩ := test_gpr_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf _ CBNZ.data rfl g.cf x g.enc (cbnzSpec x)
      (btiCases_shapeG CBNZ.exec _ [] x _ rfl Rat) (site _) g.low hend
  have hk := test_userV1_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf _ CBNZ.data rfl g.cf x g.enc (cbnzSpec x)
      (btiCases_shapeG CBNZ.exec _ [] x _ rfl Rat) (site _) hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk.1.2.2.2.2.2.2, hk.2, hp, hg,
    hk.1.1, Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach g.sep hm cfg⟩

def tbzSpec (x : TBZ.Fields) : TestSpec :=
  ⟨x.b5, x.Rt, BitTest.bitMatches 0#1 x.b5 x.b40, sign_extend (x.imm14 +++ 0#2) 64⟩

structure TbzGuard (s : State) (w : BitVec 32) (x : TBZ.Fields) : Prop where
  cf : classifyForm w = some TBZ.form
  enc : TBZ.encode x = w
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  low : (BitTest.target x.imm14 s.regs).toNat < 2 ^ 55

structure TbzPost (s t : State) (x : TBZ.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = if BitTest.bitMatches 0#1 x.b5 x.b40
    (Compare.operand x.b5 x.Rt.toNat s.regs) then
    BitTest.target x.imm14 s.regs else s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem tbz {s : State} {pc : BitVec 64} {w : BitVec 32} {x : TBZ.Fields}
    (r : Ready s pc w) (g : TbzGuard s w x) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ TbzPost s t x := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := testArm (real := Rat) I₀ rfl (fun _ _ h => h)
    IsaWitness.Export.S4.s4_fetchInstr H w _ TBZ.data rfl g.cf x g.enc (tbzSpec x)
      (btiCases_shapeG TBZ.exec _ [] x _ rfl Rat)
    (fun f m d hr => site _ m ⟨f, d, hr⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨hp, hg, _, m, ⟨_, _, reach⟩, hm⟩ := test_gpr_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf _ TBZ.data rfl g.cf x g.enc (tbzSpec x)
      (btiCases_shapeG TBZ.exec _ [] x _ rfl Rat) (site _) g.low hend
  have hk := test_userV1_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf _ TBZ.data rfl g.cf x g.enc (tbzSpec x)
      (btiCases_shapeG TBZ.exec _ [] x _ rfl Rat) (site _) hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk.1.2.2.2.2.2.2, hk.2, hp, hg,
    hk.1.1, Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach g.sep hm cfg⟩

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
