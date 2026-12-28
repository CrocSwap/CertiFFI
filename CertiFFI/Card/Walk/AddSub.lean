/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.KitL1 (addSubImmU addSubImm_hK addSubImm_hW addSubImm_hWel addSubImm_hWf_keep addSubImm_hWg addSubImm_hWk addSubImm_hWs addSubImm_hWx addSubImm_prog regForm_sp userNZCV)
open IsaWitness.Release.Export.SvebM1b (ExtraKept RegShape btiCases_shape hfw_of_fetch kit_hend_of site_bti)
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
open KitL1
open IsaWitness.Forms.Impl.Forms.AddSubImm
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

structure SpPost (s t : State) (v : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  sp : t.regs.SP_EL0 = v
  gpr : t.regs.gpr = s.regs.gpr
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem spForm {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (g : RegGuard s w) (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (dst : ¬ x.Rd.toNat < 31) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (see : Int) (ks : List Nat)
    (field : D.Fields) (enc : D.encode field = w)
    (prog : ∀ c ∈ D.cases, RegShape see ks [3921,3922,3923]
      (writeResult false op x) (resultFootprint false x) (c.prog Rat field)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ SpPost s t (addSubImmU op x (projRegs s)).1 := by
  obtain ⟨c, a, q, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := IsaWitness.Release.Export.CardRegArm.regArm (real := Rat) I₀ rfl (fun _ _ h => h)
    f D hdata (seeReset s) w hcf see ks _ _ _ field enc prog (addSubImm_hWel false op x)
    (fun f m d hr => site see m ⟨f, d, hr⟩) IsaWitness.Export.S4.s4_fetchInstr H
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  obtain ⟨_, ⟨_, _, reach⟩, _, hp, hm, hsp, hg, flags, hv, _, he⟩ := regForm_sp I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w (hfw_of_fetch B.hfetch) f D hdata hcf see ks _ _ _ field enc prog (site see)
    (addSubImm_hW false op x) (fun u => (addSubImmU op x u).1)
    (fun m _ => addSubImm_hWs op x dst m) (addSubImm_hWk op x dst) hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hsp, hg, flags,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      H reach g.sep hm cfg⟩

theorem addSp {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (dst : ¬ x.Rd.toNat < 31) (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      SpPost s t (addSubImmU false x (projRegs s)).1 :=
  spForm r g false x dst _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl cf _ _ x enc
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false false x) Rat)

theorem addGpr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (dst : x.Rd.toNat < 31) (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (addSubImmU false x (projRegs s)).1 (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl cf _ _ _
    (writeResult false false x) (resultFootprint false x) x enc
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false false x) Rat)
    (addSubImm_hW false false x) x.Rd.toNat (fun u => (addSubImmU false x u).1)
    (addSubImm_hWg false false x) userNZCV (addSubImm_hWf_keep false x)
    (addSubImm_hK false false x (.inl dst)) (addSubImm_hWx false false x)

theorem subSp {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (dst : ¬ x.Rd.toNat < 31) (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      SpPost s t (addSubImmU true x (projRegs s)).1 :=
  spForm r g true x dst _ IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data rfl cf _ _ x enc
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false true x) Rat)

theorem subGpr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (dst : x.Rd.toNat < 31) (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (addSubImmU true x (projRegs s)).1 (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data rfl cf _ _ _
    (writeResult false true x) (resultFootprint false x) x enc
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false true x) Rat)
    (addSubImm_hW false true x) x.Rd.toNat (fun u => (addSubImmU true x u).1)
    (addSubImm_hWg false true x) userNZCV (addSubImm_hWf_keep true x)
    (addSubImm_hK false true x (.inl dst)) (addSubImm_hWx false true x)

end CertiFFI.Card.Walk
end
