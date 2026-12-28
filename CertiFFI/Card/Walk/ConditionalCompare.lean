/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Walk.Reg
import IsaWitness.Release.Export.UserSveReached
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

open IsaWitness.Release.Export.KitL1 (btiArm btiForm_core extraKept_setNZCV gprVec gprVec_projRegs holdsU holdsU_eq kept_of_endAgree nzcv_of_endAgree onGpr sample_keeps)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiCases_shapeG extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans gpr_of_endAgree gpr_of_projRegs hfw_of_fetch kit_hend_of see_gpr site_bti)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reach_regs run_test)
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

open Forms.Conditional KitL1

/-- The arithmetic branch computes NZCV. The other branch installs the encoded fallback. -/
def compareU (imm sub : Bool) (o : Operands) (u : IsaWitness.Std.UserView.UserRegs) : BitVec 4 :=
  compareValue imm sub (holdsU o.condition u) o (onGpr (gprVec u))

def cmpOp (imm sub : Bool) : Operation :=
  if imm then .compareImm sub else .compareReg sub

private def cmpFlags (imm sub : Bool) (o : Operands) (a : Regs) :=
  compareValue imm sub (holds o.condition a.PSTATE) o a

private structure Compared (imm sub : Bool) (o : Operands) (a b : Regs) : Prop where
  pc : b._PC = a._PC
  bt : Register.__BranchTaken.get b = Register.__BranchTaken.get a
  gpr : b.gpr = a.gpr
  ps : b.PSTATE = (IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV (cmpFlags imm sub o a) a).PSTATE
  sp : b.SP_EL0 = a.SP_EL0
  vec : b._Z = a._Z
  extra : ExtraKept a b

private theorem cmpRun (imm sub : Bool) (o : Operands) (s : State) :
    ∃ t, (execProg (cmpOp imm sub) o).run s = .ok () t ∧
      Compared imm sub o s.regs t.regs ∧ t.mem = s.mem := by
  let taken := holds o.condition s.regs.PSTATE
  let u := IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV (cmpFlags imm sub o s.regs) s.regs
  have update_eq : update (cmpOp imm sub) taken o s.regs = u := by cases imm <;> rfl
  have body : ∃ t, (branchProg (cmpOp imm sub) taken o).run (bumpState 669 s) =
      .ok () t ∧ Compared imm sub o s.regs t.regs ∧ t.mem = s.mem := by
    simp only [branchProg, IsaWitness.Std.Prog.run_setRegs, sampleProg, run_test]
    rw [show (bumpState 669 s).regs = s.regs from rfl, update_eq]
    split
    · obtain ⟨g, p, b, ps, sp, z, fc, _, t1, t2⟩ := sample_keeps taken u
      refine ⟨_, rfl, ⟨p, b, g, ps, sp, z, fc, ?_, ?_, t1, t2⟩, rfl⟩
      · have kept := congrArg ProcState.DIT ps
        exact kept
      · have kept := congrArg ProcState.SSBS ps
        exact kept
    · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, extraKept_setNZCV _ _⟩, rfl⟩
  have sites : drawSites (cmpOp imm sub) = [669] := by cases imm <;> rfl
  simp only [execProg, sites, IsaWitness.Forms.Impl.BtiStep.bumps,
    List.foldr, IsaWitness.Std.Prog.run_bump, run_test]
  have eq : (bumpState 669 s).regs = s.regs := rfl
  rw [eq]
  unfold taken at body
  cases h : holds o.condition s.regs.PSTATE <;> simpa only [h, Bool.false_eq_true,
    ↓reduceIte] using body

theorem compareForm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (f₀ : Form) (D : FormData f₀)
    (hd : IsaWitness.Forms.Export.Inventory.fullData f₀ = some D)
    (x : D.Fields) (cf : classifyForm w = some f₀) (enc : D.encode x = w)
    (imm sub : Bool) (operands : D.Fields → Operands)
    (cases_eq : D.cases = IsaWitness.Forms.Impl.BtiStep.cases (execSpec (cmpOp imm sub) operands) f₀.seeIndex []) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w 31 0#64 (compareU imm sub (operands x) (projRegs s)) := by
  let o := operands x
  let prog := execProg (cmpOp imm sub) o
  have sh : ∀ k ∈ D.cases, BtiShape f₀.seeIndex [] prog (k.prog Rat x) := by
    rw [cases_eq]
    exact btiCases_shapeG (execSpec (cmpOp imm sub) operands) _ _ x prog rfl Rat
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := btiArm (real := Rat) I₀ rfl (fun _ _ h => h) f₀ D hd (seeReset s) w cf
    _ _ prog x enc sh (fun a => by
      obtain ⟨b, run, post, _⟩ := cmpRun imm sub o a
      exact ⟨b, run, by rw [post.ps]; rfl⟩)
    (fun f m d hr => site _ m ⟨f, d, hr⟩) IsaWitness.Export.S4.s4_fetchInstr H
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨m, reach, proj, el, hp, hm, b, post, ha⟩ :=
    btiForm_core I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w hf f₀ D hd cf _ _ prog x enc sh (Compared imm sub o) (cmpRun imm sub o)
    (fun _ _ h => ⟨h.pc, h.bt, by rw [h.ps]; rfl⟩) (site _) hend
  have eq : cmpFlags imm sub o (Register.SEE.set f₀.seeIndex m.regs) =
      compareU imm sub o (projRegs s) := by
    change compareValue imm sub (holds o.condition m.regs.PSTATE) o _ = _
    rw [compareU, ← show projRegs m = projRegs s from proj, holdsU_eq _ _ el, gprVec_projRegs]
    rfl
  have ps := (reach_regs IsaWitness.Export.S4.s4_fetchInstr H reach.choose_spec.choose_spec).2.2
  have ext := extraKept_trans (extraKept_of_prefix proj ps)
    (extraKept_trans (extraKept_see _ _) (extraKept_trans post.extra (extraKept_of_endAgree ha)))
  obtain ⟨n,z,c,v⟩ := nzcv_of_endAgree ha
  obtain ⟨sp,vec,_,_,_,_⟩ := kept_of_endAgree ha
  have hg : m.regs.gpr = s.regs.gpr := gpr_of_projRegs proj
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, ?_, ext,
    ⟨hp, ?_, ?_, ?_, ext.2.2.2.1, ext.2.2.2.2, m, reach, hm⟩,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach.choose_spec.choose_spec g.sep hm cfg⟩
  · intro i
    rw [vec, post.vec]
    exact congrFun (congrArg IsaWitness.Std.UserView.UserRegs.vlow proj) i
  · rw [gpr_of_endAgree ha, post.gpr, see_gpr, hg]
    simp [Vector.setIfInBounds, Array.setIfInBounds]
  · rw [n,z,c,v,post.ps,eq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [sp, post.sp]
    exact congrArg IsaWitness.Std.UserView.UserRegs.sp proj

end CertiFFI.Card.Walk
end
