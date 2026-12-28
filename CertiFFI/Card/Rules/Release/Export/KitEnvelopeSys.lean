/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import IsaWitness.ModelIface.Step.Export.Dit
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
public import IsaWitness.Release.Export.KitLdpPostFacts

/-!
# `Release.Export.KitEnvelopeSys`: Rules-layer execution lemmas for DIT/SSBS/SB system ops

Uses only card-interface modules (`IsaWitness.ModelIface.Step.Export.Dit`, `SvebM1b.run_*`,
`SysTable.checkSystemAccess_off`) so `C-card` passes with zero vocabulary violations.
-/

open IsaWitness.Release.Export.SvebM1b (run_call)
open IsaWitness.Release.Export.SvebM1b (run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

theorem dit_frame_regs (d : BitVec 1) :
    Footprint.Frames [.pstate .DIT] (fun r : Regs =>
      { r with PSTATE := { r.PSTATE with DIT := d } }) := fun _ => rfl

theorem ssbs_frame_regs (d : BitVec 1) :
    Footprint.Frames [.pstate .SSBS] (fun r : Regs =>
      { r with PSTATE := { r.PSTATE with SSBS := d } }) := fun _ => rfl

private theorem sysSeq_ok (s v : State) (b : Bool) (c d : Call Unit)
    (hb : btiFault s = false) (hc : c.run s = .ok () s) (hd : d.run s = .ok () v) :
    (IsaWitness.Forms.Impl.EodCases.eodW b
      (sysSeq c d)).run s = .ok () v := by
  have h : (sysSeq c d).run s = .ok () v := by
    unfold sysSeq
    rw [run_call _ _ s () s hc, run_call _ _ s () v hd]; rfl
  cases b
  · exact h
  · show (Prog.test btiFault _ _).run s = _; rw [run_test, hb]; exact h

theorem sb_run (b : Bool) (sX : State)
    (hbt : btiFault { sX with regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex sX.regs } = false)
    (hfeat : featureAt sX.regs .FEAT_SB = true) :
    let v : State := { sX with regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex sX.regs }
    (IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b
        ((IsaWitness.Forms.Impl.FeatureProgram.wrap .FEAT_SB
          (IsaWitness.Forms.Impl.Forms.System.callBody fun _ => Call.barrier (.Barrier_SB ()))).prog ()))).run sX =
      .ok () { v with events := v.events.push (.barrier (.Barrier_SB ())) } := by
  let v : State := { sX with regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex sX.regs }
  dsimp only
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
  rw [run_setRegs]
  change (IsaWitness.Forms.Impl.EodCases.eodW b
    ((IsaWitness.Forms.Impl.FeatureProgram.wrap .FEAT_SB
      (IsaWitness.Forms.Impl.Forms.System.callBody fun _ => Call.barrier (.Barrier_SB ()))).prog ())).run v = _
  have he : ∀ p : Prog, (IsaWitness.Forms.Impl.EodCases.eodW b p).run v = p.run v := fun p => by
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run v = _; rw [run_test, hbt]; rfl
  rw [he]
  unfold IsaWitness.Forms.Impl.FeatureProgram.wrap IsaWitness.Forms.Impl.Forms.System.callBody
  rw [run_test, show featureAt v.regs .FEAT_SB = true from hfeat]; simp only [↓reduceIte]
  have hbar : (Call.barrier (.Barrier_SB ())).run v =
      .ok () { v with events := v.events.push (.barrier (.Barrier_SB ())) } := rfl
  rw [run_call _ _ v () _ hbar]; rfl

theorem mrs_dit_run [IsaWitness.ModelIface.Step.StepFacts] (rt : BitVec 5) (b : Bool) (sX : State)
    (hbt : btiFault { sX with regs := Register.SEE.set Mrs.form.seeIndex sX.regs } = false)
    (hTme : featureAt sX.regs .FEAT_TME = false)
    (hel : sX.regs.PSTATE.EL = EL0) :
    let v : State := { sX with regs := Register.SEE.set Mrs.form.seeIndex sX.regs }
    (IsaWitness.Forms.Impl.BtiStep.decodePrefix Mrs.form.seeIndex []
      (Mrs.body b ⟨1, 3, 4, 2, 5, rt⟩)).run sX =
      .ok () { skipState [2895, 2896] v with
        regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ sX.regs.PSTATE.DIT +++ 0#24) v.regs } := by
  let v : State := { sX with regs := Register.SEE.set Mrs.form.seeIndex sX.regs }
  have hc : (Call.sys (.accessCheck 3#2 3#3 4#4 2#4 5#3 rt 1#1)).run v = .ok () v :=
    IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 5#3 rt 1#1 v hTme
  have hr := IsaWitness.Std.SysTable.Dit.read rt v hel
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix Mrs.body
  rw [run_setRegs]
  exact sysSeq_ok v _ b _ _ hbt hc hr

theorem msr_imm_dit_run [IsaWitness.ModelIface.Step.StepFacts] (crm : BitVec 4)
    (hok : MsrImmediate.rawEncode ⟨3, crm, 2⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, crm, 2⟩ ≠ 0xD500401F#32)
    (b : Bool) (sX : State)
    (hbt : btiFault { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs } = false)
    (hTme : featureAt sX.regs .FEAT_TME = false)
    (hfeat : featureAt sX.regs .FEAT_DIT = true) :
    let v : State := { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs }
    let wS : State := skipState [4662, 4663] v
    let y : MsrImmediate.Fields := ⟨⟨3, crm, 2⟩, hok⟩
    (IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y))).run sX =
      .ok () { wS with regs := { v.regs with PSTATE := { v.regs.PSTATE with DIT := BitVec.access crm 0 } } } := by
  let v : State := { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs }
  let wS : State := skipState [4662, 4663] v
  let y : MsrImmediate.Fields := ⟨⟨3, crm, 2⟩, hok⟩
  dsimp only
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
  rw [run_setRegs]
  have he : (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)).run v = (MsrImmediate.complete y).run v := by
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run v = _; rw [run_test, hbt]; rfl
  change (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)).run v = _
  rw [he]
  unfold MsrImmediate.complete
  have hc : (Call.sys (.accessCheck 0#2 3#3 4#4 crm 2#3 31#5 0#1)).run v = .ok () v :=
    IsaWitness.Std.SysTable.checkSystemAccess_off 0#2 3#3 4#4 crm 2#3 31#5 0#1 v hTme
  change (Prog.call (fun _ => Call.sys (.accessCheck 0#2 3#3 4#4 crm 2#3 31#5 0#1)) _).run v = _
  rw [run_call _ _ v () v hc]
  change (MsrImmediate.featureGate .FEAT_DIT .PSTATEField_DIT crm).run wS = _
  change (Prog.test (fun u => featureAt u.regs .FEAT_DIT)
    (MsrImmediate.writePState .PSTATEField_DIT crm) undefinedExit).run wS = _
  rw [run_test, show featureAt wS.regs .FEAT_DIT = true from hfeat]; simp only [↓reduceIte, MsrImmediate.writePState]
  have hw : (Call.sys (.writePState .PSTATEField_DIT crm)).run wS = .ok ()
      { wS with regs := { v.regs with PSTATE := { v.regs.PSTATE with DIT := BitVec.access crm 0 } } } := by
    have h : execute_aarch64_instrs_system_register_cpsr .PSTATEField_DIT crm wS =
        .ok () { wS with regs := { wS.regs with PSTATE := { wS.regs.PSTATE with
          DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access crm 0]) } } } := rfl
    have bit : ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d := by decide
    rw [bit] at h; exact h
  rw [run_call _ _ wS () _ hw]; rfl

theorem msr_imm_ssbs_run [IsaWitness.ModelIface.Step.StepFacts] (crm : BitVec 4)
    (hok : MsrImmediate.rawEncode ⟨3, crm, 1⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, crm, 1⟩ ≠ 0xD500401F#32)
    (b : Bool) (sX : State)
    (hbt : btiFault { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs } = false)
    (hTme : featureAt sX.regs .FEAT_TME = false)
    (hfeat : featureAt sX.regs .FEAT_SSBS = true) :
    let v : State := { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs }
    let wS : State := skipState [4662, 4663] v
    let y : MsrImmediate.Fields := ⟨⟨3, crm, 1⟩, hok⟩
    (IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y))).run sX =
      .ok () { wS with regs := { v.regs with PSTATE := { v.regs.PSTATE with SSBS := BitVec.access crm 0 } } } := by
  let v : State := { sX with regs := Register.SEE.set MsrImmediate.form.seeIndex sX.regs }
  let wS : State := skipState [4662, 4663] v
  let y : MsrImmediate.Fields := ⟨⟨3, crm, 1⟩, hok⟩
  dsimp only
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
  rw [run_setRegs]
  have he : (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)).run v = (MsrImmediate.complete y).run v := by
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run v = _; rw [run_test, hbt]; rfl
  change (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)).run v = _
  rw [he]
  unfold MsrImmediate.complete
  have hc : (Call.sys (.accessCheck 0#2 3#3 4#4 crm 1#3 31#5 0#1)).run v = .ok () v :=
    IsaWitness.Std.SysTable.checkSystemAccess_off 0#2 3#3 4#4 crm 1#3 31#5 0#1 v hTme
  change (Prog.call (fun _ => Call.sys (.accessCheck 0#2 3#3 4#4 crm 1#3 31#5 0#1)) _).run v = _
  rw [run_call _ _ v () v hc]
  change (MsrImmediate.featureGate .FEAT_SSBS .PSTATEField_SSBS crm).run wS = _
  change (Prog.test (fun u => featureAt u.regs .FEAT_SSBS)
    (MsrImmediate.writePState .PSTATEField_SSBS crm) undefinedExit).run wS = _
  rw [run_test, show featureAt wS.regs .FEAT_SSBS = true from hfeat]; simp only [↓reduceIte, MsrImmediate.writePState]
  have hw : (Call.sys (.writePState .PSTATEField_SSBS crm)).run wS = .ok ()
      { wS with regs := { v.regs with PSTATE := { v.regs.PSTATE with SSBS := BitVec.access crm 0 } } } := by
    have h : execute_aarch64_instrs_system_register_cpsr .PSTATEField_SSBS crm wS =
        .ok () { wS with regs := { wS.regs with PSTATE := { wS.regs.PSTATE with
          SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access crm 0]) } } } := rfl
    have bit : ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d := by decide
    rw [bit] at h; exact h
  rw [run_call _ _ wS () _ hw]; rfl

theorem msr_dit_run [IsaWitness.ModelIface.Step.StepFacts] (rt : BitVec 5) (b : Bool) (sX : State)
    (hbt : btiFault { sX with regs := Register.SEE.set Msr.form.seeIndex sX.regs } = false)
    (hTme : featureAt sX.regs .FEAT_TME = false)
    (hu0 : Debug.UserCtx sX) :
    let v : State := { sX with regs := Register.SEE.set Msr.form.seeIndex sX.regs }
    (IsaWitness.Forms.Impl.BtiStep.decodePrefix Msr.form.seeIndex []
      (Msr.body b ⟨1, 3, 4, 2, 5, rt⟩)).run sX =
      .ok () { skipState ([2897] ++ IsaWitness.Std.SysTable.pmuMaskSites v.regs ++ [2898, 2899]) v with
        regs := { v.regs with PSTATE := { v.regs.PSTATE with
          DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt sX.regs) 24]) } } } := by
  let v : State := { sX with regs := Register.SEE.set Msr.form.seeIndex sX.regs }
  have hu : Debug.UserCtx v := ⟨hu0.el0, hu0.aarch64, hu0.noAArch32Above, hu0.securityEncoding, hu0.aa64el0, hu0.pmuCounters⟩
  have hc : (Call.sys (.accessCheck 3#2 3#3 4#4 2#4 5#3 rt 0#1)).run v = .ok () v :=
    IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 5#3 rt 0#1 v hTme
  have hr := IsaWitness.Std.SysTable.Dit.write rt v hu
  change (let wS := skipState ([2897] ++ IsaWitness.Std.SysTable.pmuMaskSites v.regs ++ [2898, 2899]) v
    let x := IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt wS.regs
    AArch64_SysRegWrite 3 3 4 2 5 rt.toNat v =
      .ok () { wS with regs := { wS.regs with PSTATE := { wS.regs.PSTATE with
        DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24]) } } }) at hr
  dsimp only at hr
  rw [IsaWitness.Std.SysTable.Dit.skip_regs] at hr
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix Msr.body
  rw [run_setRegs]
  exact sysSeq_ok v _ b _ _ hbt hc hr

end CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys
end
