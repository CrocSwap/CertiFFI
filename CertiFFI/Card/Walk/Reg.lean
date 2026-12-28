/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Advance
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept RegShape site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

structure RegGuard (s : State) (w : BitVec 32) : Prop where
  small : Small s
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)

structure RegPost (s t : State) (w : BitVec 32) (d : Nat) (v : BitVec 64) (fl : BitVec 4) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  out : Step.RegOut w s t d v fl
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem regForm {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (g : RegGuard s w) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog Rat x))
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : IsaWitness.Std.UserView.UserRegs → BitVec 64)
    (hWg : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).gpr = m.regs.gpr.setIfInBounds d (F (projRegs m)))
    (G : IsaWitness.Std.UserView.UserRegs → BitVec 4)
    (hWf : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).PSTATE.N = Sail.BitVec.extractLsb (G (projRegs m)) 3 3 ∧
      (Wr m.regs).PSTATE.Z = Sail.BitVec.extractLsb (G (projRegs m)) 2 2 ∧
      (Wr m.regs).PSTATE.C = Sail.BitVec.extractLsb (G (projRegs m)) 1 1 ∧
      (Wr m.regs).PSTATE.V = Sail.BitVec.extractLsb (G (projRegs m)) 0 0)
    (hK : ∀ r : Regs, (Wr r).SP_EL0 = r.SP_EL0 ∧ (Wr r)._Z = r._Z ∧ (Wr r).FPCR = r.FPCR ∧
      (Wr r).FPSR = r.FPSR ∧ (Wr r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Wr r).bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0)
    (hWx : ∀ r : Regs, IsaWitness.Release.Export.SvebM1b.ExtraKept r (Wr r))
    : ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w d (F (projRegs s)) (G (projRegs s)) := by
  obtain ⟨c, a, q, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := IsaWitness.Release.Export.CardRegArm.regArm (real := Rat) I₀ rfl (fun _ _ h => h)
    f D hdata (seeReset s) w hcf see ks sites Wr fp x hx hprog (fun r => (hW r).2.2)
    (fun f m d hr => site see m ⟨f, d, hr⟩) IsaWitness.Export.S4.s4_fetchInstr H
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteReg w) site
  have out := Step.nzcvStep I₀ rfl fullInventory (fun _ => w) (fun _ => LineCert.siteReg w)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 f D hdata hcf see ks sites Wr fp x hx hprog hW d F hWg G hWf hK (fun _ h => h) s t rd cyc
  obtain ⟨hv, he⟩ := Step.regKeep I₀ rfl fullInventory (fun _ => w) (fun _ => LineCert.siteReg w)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 f D hdata hcf see ks sites Wr fp x hx hprog hW d F hWg G hWf hK hWx (fun _ h => h) s t rd cyc
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, out, ?_⟩
  obtain ⟨_, _, _, _, _, _, m, ⟨_, _, reach⟩, hm⟩ := out
  exact Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr H reach g.sep hm cfg
end CertiFFI.Card.Walk
end
