/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Direct
public import CertiFFI.Card.Walk.Branch
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.SvebM1b (ExtraKept UserKeptV1 formAvoidsOkPL_append_left hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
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

/-- `B.cond` with the kept registers, flags included. -/
structure BcondKept (s t : State) (x : BCond.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = if IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
    Cond.target x.imm19 s.regs else s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q
  kept : UserKeptV1 s.regs t.regs

theorem bcondKept {s : State} {pc : BitVec 64} {w : BitVec 32} {x : BCond.Fields}
    (r : Ready s pc w) (g : BcondGuard s w x) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ BcondKept s t x := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : Step.siteBcond w (seeReset s) := by
    rintro m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr BCond.form.seeIndex B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := IsaWitness.Release.Export.KitBranch.bcondArm (real := Rat) I₀ rfl (fun _ _ h => h)
    IsaWitness.Export.S4.s4_fetchInstr H w g.cf x g.enc
    (fun f m d hr => site m ⟨f, d, hr⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨hp, hg, _, m, ⟨_, _, reach⟩, hm⟩ := IsaWitness.Release.Export.KitBranch.bcond_gpr_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf g.cf x g.enc site g.low hend
  have hk := IsaWitness.Release.Export.KitBranch.bcond_userV1_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf g.cf x g.enc site hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk.1.2.2.2.2.2.2, hk.2, hp, hg,
    hk.1.1, Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach g.sep hm cfg, hk⟩
open Forms.Branch
namespace Table
variable {a : Table} {s₀ : State} {i : Nat}

/-- `B.cond` as a table step whose next-row test may use the kept flags. -/
theorem bcondStepKept (good : a.Valid) (n : a.Next i) (x : BCond.Fields)
    (cf : classifyForm (a.word i) = some BCond.form) (enc : BCond.encode x = a.word i)
    (low : (destination (a.pc i) x.imm19).toNat < 2^55)
    (pc : ∀ s, a.At s₀ i s → (if IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
        destination (a.pc i) x.imm19 else a.pc i + 4#64) = a.pc (i+1))
    (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : ∀ s t, a.At s₀ i s → UserKeptV1 s.regs t.regs → a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r⟩ := bcondKept (x := x) h.cur.ready
    ⟨cf,enc,n.nr,formAvoidsOkPL_append_left n.cont.av,h.cur.bt,h.cur.sep,by
      unfold Cond.target
      rw [h.pc]
      exact low⟩
  refine ⟨t,h.plain good n r.cycle r.extra r.vec (fun q _ => r.frame q) ?_
    (by rw [r.gpr,h.gpr,gp]) (r.sp.trans (h.sp.trans sp)) v (test s t h r.kept)⟩
  rw [r.pc]
  unfold Cond.target
  rw [h.pc]
  exact pc s h

end Table
end CertiFFI.Card.Walk
end
