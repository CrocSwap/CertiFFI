/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Export.KitBranchFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (case_transfer hfw_of_fetch kit_hend_of)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reach_regs)
open IsaWitness.Release.Export.Walk (AtExec)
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
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle

/-- The instruction body has a normal result at each reachable execute state.
The effect can record memory changes as well as register changes. -/
structure Mid (effect : State → State → Prop) (a b : State) : Prop where
  pc : b.regs._PC = a.regs._PC
  bt : Register.__BranchTaken.get b.regs = Register.__BranchTaken.get a.regs
  ps : b.regs.PSTATE = a.regs.PSTATE
  post : effect a b

structure Frame (s t : State) (w : BitVec 32) (a b : State) : Prop where
  reach : AtExec s w a
  proj : projRegs a = projRegs (seeReset s)
  ps : a.regs.PSTATE = s.regs.PSTATE
  pc : t.regs._PC = s.regs._PC + 4#64
  mem : t.mem = b.mem
  cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q
  agree : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] b.regs t.regs
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V

theorem straight {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (shape : Prog → Prop) (hc : ∀ c ∈ D.cases, shape (c.prog Rat x))
    (effect : State → State → Prop)
    (run : ∀ a, AtExec s w a → ∀ p, shape p → ∃ b, p.run a = .ok () b ∧ Mid effect a b) :
    ∃ t, UserCycle Rat fullInventory s t ∧ ∃ a b, Frame s t w a b ∧ effect a b := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have exec : ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ Mid effect e b := by
    intro a e d cs hr hf
    have go := fun (d' : DecodedForm fullInventory) (hd : classify fullInventory w = some d')
        (k : Case d'.witness.spec.Fields) (hk : k ∈ d'.witness.spec.cases) =>
      run a hr _ (case_transfer I₀ rfl (real := Rat) H.invCanon f D hdata w hcf x hx shape hc d' hd k hk)
    obtain ⟨hcs, _, harm⟩ := hf
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
    · exact ⟨rfl, go d hd cs hcs⟩
    · obtain ⟨_, hok, _⟩ := go d0 hd0 c0 hc0
      rw [hok] at herr
      cases herr
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have arm : FormRunOkAt Rat fullInventory (seeReset s) w := by
    intro sf a e drawn d cs hr hf
    obtain ⟨he, b, hb, post⟩ := exec ⟨sf, drawn, hr⟩ hf
    refine ⟨b, hb, ?_⟩
    rw [post.ps, he, (reach_regs hS4 H hr).2.2]
    exact r.el
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  refine ⟨t, cyc, ?_⟩
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  obtain ⟨_, hout, hnexc, _⟩ := cyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr v sFetch a e b d cs hform hfetch hexec hmid he _ =>
    have hw := hfw_of_fetch B.hfetch _ _ hfetch
    subst v
    have ha := hend a e b d cs hform hexec
    obtain ⟨hes, y, hok, post⟩ := exec hexec hform
    have hm : (cs.prog Rat d.fields).run e = .ok () b := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [hok] at h; cases h
    rw [hok] at hm
    cases hm
    subst e
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hp := projRegs_of_execForm IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H hre hform
    have hbr := IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre
    have hps := (reach_regs hS4 H hre).2.2
    have fl := IsaWitness.Release.Export.KitL1.nzcv_of_endAgree (ha hok)
    rw [post.ps, hps] at fl
    refine ⟨a, b, ⟨⟨sF, drawn, hre⟩, hp, hps, ?_, he.memPreserved, cfg, ha hok, fl⟩, post.post⟩
    rw [he.pcAdvance, post.bt, post.pc, hbr.1, show Register.__BranchTaken.get a.regs = false from hbr.2]
    rfl
end CertiFFI.Card.Walk
end
