/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.MpamEL0
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SysAccessProjection
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr

/-! # User D1167 (`SysErrorCalls`, Row 235): projected `ErrorCalls` for `[.sys, .userSys]` -/

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Syndrome
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3UserSysCallsTSub
open IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
open IsaWitness.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false

private theorem stepOK_to_runOK2_true {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 (fun _ => True) Iw E r := by
  cases r with
  | ok _ _ => trivial
  | error e t =>
    cases e with
    | User eu => exact h
    | _ => exact h

private theorem takenInv_refl (u : State) : TakenInv u u :=
  ⟨rfl, fun _ h => (h rfl).elim,
    fun _ _ _ _ _ _ => by simp [DescStep, Translate.FlagsOnly], fun _ h => h⟩

private theorem execInvW_nil_self {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    ExecInvW ([] : Footprint) u u := by
  have hw := hi.1.1.1
  refine ⟨⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun _ => rfl, takenInv_refl u⟩,
    fun k _ => LocAlg.copy_self k u.regs⟩, rfl⟩

private theorem regs_eq_of_execInvW_nil {u v : State} (h : ExecInvW ([] : Footprint) u v) :
    v.regs = u.regs := h.2

private theorem el2Enabled_of_el2At [IsaWitness.ModelIface.ModelFacts.ForArch]
    {v : State} (h32 : noAArch32Above v.regs) (h64 : featureAt v.regs .FEAT_AA64EL0 = true)
    (h : SimdAccess.el2At v.regs = true) :
    (el2Enabled v).1 = true := by
  have h1 := IsaWitness.Std.Mem.el2_run v.regs h32 h64 v rfl
  have h2 := IsaWitness.Std.Regime.el2Enabled_run v
  rw [h1] at h2
  exact (EStateM.Result.ok.inj h2).1.symm.trans h

private theorem trap024_takenRegs
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    Trap024OK ([] : Footprint) u (TakenRegs r) := by
  intro v target ec hv hec hroute
  have hr : v.regs = u.regs := regs_eq_of_execInvW_nil hv
  have hpu : projRegs v = projRegs u := projRegs_congr hr
  have hpr : projRegs u = projRegs r := projRegs_of_execInvP hi
  have hroute' : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled v).1 = true) :=
    hroute.imp_right fun ⟨h2, hel2⟩ =>
      ⟨h2, el2Enabled_of_el2At hv.1.1.1.1.user.noAArch32Above hv.1.1.1.1.user.aa64el0
        (hr.symm ▸ hel2)⟩
  have hsup : ec = 0 ∨ ec = 7 ∨ ec = 24 := hec.imp_right Or.inr
  have hrun := sysAccess_runOK2 (Is := fun _ => True) hv.1.1 hpu hroute' hsup
  have frame := hv.1.1.2.1
  obtain ⟨_, _, t, _, _, _, _, _, htr, _, _, _, _⟩ :=
    IsaWitness.ModelIface.Step.UserSys.Facts.sys_take v hv.1.1.1 frame.1.1 frame.1.2.1
      frame.2 target ec hroute' hsup
  rw [htr] at hrun
  refine ⟨t, htr, fun hne => ?_⟩
  have h2 : t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs u := by
    simpa [RunOK2, IsExceptionTaken] using hrun.2
  have ⟨hep, hpt⟩ := h2 hne
  exact ⟨hep, hpt.trans hpr⟩

private theorem trap07_takenRegs
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    Trap07OK ([] : Footprint) u (TakenRegs r) := by
  intro v target ec hv hec hroute
  have hr : v.regs = u.regs := regs_eq_of_execInvW_nil hv
  have hpu : projRegs v = projRegs u := projRegs_congr hr
  have hpr : projRegs u = projRegs r := projRegs_of_execInvP hi
  have hroute' : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled v).1 = true) :=
    hroute.imp_right fun ⟨h2, hel2⟩ =>
      ⟨h2, el2Enabled_of_el2At hv.1.1.1.1.user.noAArch32Above hv.1.1.1.1.user.aa64el0
        (hr.symm ▸ hel2)⟩
  have hsup : ec = 0 ∨ ec = 7 ∨ ec = 24 := hec.imp_right Or.inl
  have hrun := sysAccess_runOK2 (Is := fun _ => True) hv.1.1 hpu hroute' hsup
  have frame := hv.1.1.2.1
  obtain ⟨_, _, t, _, _, _, _, _, htr, _, _, _, _⟩ :=
    IsaWitness.ModelIface.Step.UserSys.Facts.sys_take v hv.1.1.1 frame.1.1 frame.1.2.1
      frame.2 target ec hroute' hsup
  rw [htr] at hrun
  refine ⟨t, htr, fun hne => ?_⟩
  have h2 : t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs u := by
    simpa [RunOK2, IsExceptionTaken] using hrun.2
  have ⟨hep, hpt⟩ := h2 hne
  exact ⟨hep, hpt.trans hpr⟩

private theorem copy_of_restore_disj {fp : Footprint} {s t : Regs} {k : Loc}
    (hfp : fp.restore s t = s) (hdis : ∀ l ∈ fp, LocAlg.overlap k l = false) :
    k.copy t s = s := by
  calc k.copy t s = k.copy t (fp.restore s t) := by rw [hfp]
    _ = fp.restore s (k.copy t t) := LocAlg.copy_restore_comm hdis t s t
    _ = s := by rw [LocAlg.copy_self, hfp]

private theorem fpEl3_takenRegs
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    FpEl3OK ([] : Footprint) u (TakenRegs r) := by
  intro v hv hEl3 _
  have hr : v.regs = u.regs := regs_eq_of_execInvW_nil hv
  have hp : projRegs v = projRegs r := (projRegs_congr hr).trans (projRegs_of_execInvP hi)
  have user := hv.1.1.1.1.user
  have frame := hv.1.1.2.1
  obtain ⟨rec, entry, t, same, ctx, quiet, take, run, hEL, receipt⟩ :=
    sys_take_el3_pf v hv.1.1.1 frame.1.1 frame.1.2.1 frame.2 hEl3
  refine ⟨t, run, fun _ => ?_⟩
  have he : EL3 = 1#2 ∨ EL3 = 2#2 ∨ EL3 = 3#2 := .inr (.inr rfl)
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id receipt
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := v.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he hEL receipt kept
    (hV.low EL3 rec _ _ entry ctx quiet _ t take)
  have hFeats : t.regs.FeatureImpl = v.regs.FeatureImpl := by
    have h1 := congrArg Regs.FeatureImpl
      (copy_of_restore_disj fp (k := .field .FeatureImpl) (by decide))
    simpa [Loc.copy, same.1] using h1
  have hScr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get v.regs := by
    have h1 := congrArg Register.SCR_EL3.get
      (copy_of_restore_disj fp (k := .bBitVec_64 .SCR_EL3) (by decide))
    simpa [Loc.copy, same.1] using h1
  have hMdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get v.regs := by
    have h1 := congrArg Register.MDSCR_EL1.get
      (copy_of_restore_disj fp (k := .bBitVec_64 .MDSCR_EL1) (by decide))
    simpa [Loc.copy, same.1] using h1
  have hSpe : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get v.regs := by
    have h1 := congrArg Register.SPESampleInFlight.get
      (copy_of_restore_disj fp (k := .bBool .SPESampleInFlight) (by decide))
    simpa [Loc.copy, same.1] using h1
  have hFeat : ∀ f, featureAt t.regs f = featureAt v.regs f := fun f => by
    unfold featureAt; rw [hFeats]
  have hEp : CycleEpilogueReady t := by
    refine ⟨hSpe.trans hv.1.1.1.1.off.speIdle, fun _ => ?_⟩
    refine ⟨(hFeat .FEAT_RME).trans hv.1.1.1.2.1, ?_, ?_, ?_,
      (hFeat .FEAT_AA64EL0).trans user.aa64el0, ?_, ?_⟩
    · unfold haveEL; simp only [hFeat]; exact hv.1.1.1.2.2.1
    · rw [hScr]; exact hv.1.1.1.2.2.2
    · refine ⟨(hFeat .FEAT_AA32EL1).trans user.noAArch32Above.1,
        (hFeat .FEAT_AA32EL2).trans user.noAArch32Above.2.1,
        (hFeat .FEAT_AA32EL3).trans user.noAArch32Above.2.2⟩
    · intro h2; rw [hEL] at h2; cases h2
    · rw [hMdscr]; exact hv.1.1.1.1.off.mdscr.1
  exact ⟨hEp, by rw [eq, projRegs_congr same.1, projRegs_pc_el0 user.el0, hp]⟩

/-- Projected terminal error obligation for `MRS Xt, <userReg>`. -/
theorem userSysRead_errorOK
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.read reg t)).run u) :=
  stepOK_to_runOK2_true (userSysRead_step_anyIw
    (trap024_takenRegs hi) (trap07_takenRegs hi) (fpEl3_takenRegs hi)
    (execInvW_nil_self hi) reg t)

/-- Projected terminal error obligation for writable `MSR <userReg>, Xt`. -/
theorem userSysWrite_errorOK_of_writable
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hw : reg.writable = true) (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.write reg t)).run u) :=
  stepOK_to_runOK2_true (userSysWrite_step_anyIw
    (trap024_takenRegs hi) (trap07_takenRegs hi) (fpEl3_takenRegs hi)
    (execInvW_nil_self hi) reg hw t)

private theorem sysRow_run_eq_userSysReg_w (row : SysRow) (t : BitVec 5) :
    ∃ r : UserSysReg, (row.dir = .read ∨ r.writable = true) ∧
      (Call.userSys (.keyed row t)).run =
        if row.dir = .read then (Call.userSys (.read r t)).run
        else (Call.userSys (.write r t)).run := by
  obtain ⟨r, hkey, hw⟩ := row.el0
  refine ⟨r, hw, ?_⟩
  have hop0 : row.op0 = r.op0 := by simp only [SysRow.op0, UserSysReg.op0, hkey]
  have hop1 : row.op1 = r.op1 := by simp only [SysRow.op1, UserSysReg.op1, hkey]
  have hcrn : row.crn = r.crn := by simp only [SysRow.crn, UserSysReg.crn, hkey]
  have hcrm : row.crm = r.crm := by simp only [SysRow.crm, UserSysReg.crm, hkey]
  have hop2 : row.op2 = r.op2 := by simp only [SysRow.op2, UserSysReg.op2, hkey]
  cases hdir : row.dir <;>
    simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hdir,
      hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_true, decide_false]

/-- Projected terminal error obligation for keyed `MRS`/`MSR`. -/
theorem userSysKeyed_errorOK
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (row : SysRow) (t : BitVec 5)
    (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.keyed row t)).run u) := by
  obtain ⟨reg, hw, he⟩ := sysRow_run_eq_userSysReg_w row t
  rw [he]
  by_cases hd : row.dir = .read
  · rw [ite_eq_left hd]; exact userSysRead_errorOK reg t hi
  · rw [ite_eq_right hd]; exact userSysWrite_errorOK_of_writable reg t (hw.resolve_left hd) hi

private theorem runOK2_true_of_ok {α : Type} {Iw E : State → Prop} {m : SailM α} {u : State}
    (h : ∃ v t, m u = .ok v t) : RunOK2 (fun _ => True) Iw E (m u) := by
  obtain ⟨_, _, e⟩ := h
  rw [e]; trivial

private theorem field_of_scope {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    {field : PSTATEField}
    (hQ : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true) :
    field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] := by
  rcases hQ with h | h
  · exact h
  · have hNoSme : featureAt u.regs .FEAT_SME = false := hi.1.1.1.2.1.1.1.2.2.2.1
    rw [hNoSme] at h; cases h

private theorem cpsr_ok {field : PSTATEField} (operand : BitVec 4)
    (hf : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr]) (u : State) :
    ∃ v t, execute_aarch64_instrs_system_register_cpsr field operand u = .ok v t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Projected terminal error obligation for `Call.sys (.writePState ..)`. -/
theorem writePState_errorOK {W : Footprint} {r u : State} (field : PSTATEField)
    (operand : BitVec 4) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u (.sys (.writePState field operand))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.writePState field operand)).run u) := by
  have hQ : PartTakenQ u (.sys (.writePState field operand)) := hq.scope
  exact runOK2_true_of_ok (cpsr_ok operand (field_of_scope hi hQ) u)

/-- Projected terminal error obligation for `Call.userSys (.msrImm ..)`. -/
theorem msrImm_errorOK
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    {W : Footprint} {r u : State} (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
    (field : PSTATEField) (operand : BitVec 4) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u (.userSys (.msrImm op1 crm op2 field operand))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.msrImm op1 crm op2 field operand)).run u) := by
  have hQ : PartTakenQ u (.userSys (.msrImm op1 crm op2 field operand)) := hq.scope
  obtain ⟨v, t, e⟩ := cpsr_ok operand (field_of_scope hi hQ) u
  have hNoTme : featureAt u.regs .FEAT_TME = false := hi.1.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 0#2 op1 4#4 crm op2 31#5 0#1 u hNoTme
  refine runOK2_true_of_ok ⟨v, t, ?_⟩
  show (do AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1
           execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) u = _
  simp only [bind, EStateM.bind, hChk]
  exact e

/-- Projected non-terminal error obligation for `Call.sys (.accessCheck ..)`. -/
theorem accessCheck_errorOK
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    {W : Footprint} {r u : State} (op0 : BitVec 2) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (dir : BitVec 1)
    (hi : ExecInvP W r u) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.accessCheck op0 op1 crn crm op2 rt dir)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hi.1.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off op0 op1 crn crm op2 rt dir u hNoTme
  change RunOK2 _ _ _ (AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir u)
  rw [hChk]
  exact hi

private theorem chkfeat_ok {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    ∃ v t, (Call.userSys (.hint .SystemHintOp_CHKFEAT)).run u = .ok v t := by
  have hNoGcs : featureAt u.regs .FEAT_GCS = false := hi.1.1.1.2.1.1.1.2.2.2.2.2.2.2.1
  have hHaveGcs : HaveGCS () u = .ok false u := by
    unfold HaveGCS IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    change EStateM.Result.ok (featureAt u.regs .FEAT_GCS) u = EStateM.Result.ok false u
    rw [hNoGcs]
  have hRead : X_read 16 64 u = .ok (if (16 : Nat) = 31 then 0#64 else u.regs.gpr[16]?.getD 0) u :=
    IsaWitness.Std.Regs.x_read64_total_spec 16 u (by omega)
  have hWrite : ∀ v, ∃ t, X_set 16 64 v u = .ok () t := fun v =>
    ⟨_, IsaWitness.Std.Regs.x_write64_total_spec 16 v u (by omega)⟩
  change ∃ v t, (do
    let w__8 ← X_read 16 64
    let w__9 ← AArch64_ChkFeat w__8
    X_set 16 64 w__9) u = .ok v t
  simp only [bind, EStateM.bind, hRead]
  unfold AArch64_ChkFeat
  simp only [bind, EStateM.bind, pure, EStateM.pure, hHaveGcs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t, ht⟩ := hWrite _
  exact ⟨(), t, ht⟩

/-- Projected terminal error obligation for EL0 hints (`WFET`/`WFIT` excluded by `PartTakenQ`;
all simple hints including `CHKFEAT` proved directly; `ESB`/`WFE`/`WFI` supplied as residuals). -/
theorem hint_errorOK
    {W : Footprint} {r u : State} (h : SystemHintOp) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u (.userSys (.hint h)))
    (rest : h = .SystemHintOp_ESB ∨ h = .SystemHintOp_WFE ∨ h = .SystemHintOp_WFI →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.userSys (.hint h)).run u)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint h)).run u) := by
  have hQ : PartTakenQ u (.userSys (.hint h)) := hq.scope
  cases h with
  | SystemHintOp_ESB => exact rest (.inl rfl)
  | SystemHintOp_WFE => exact rest (.inr (.inl rfl))
  | SystemHintOp_WFI => exact rest (.inr (.inr rfl))
  | SystemHintOp_WFET => exact absurd hQ (by simp [PartTakenQ])
  | SystemHintOp_WFIT => exact absurd hQ (by simp [PartTakenQ])
  | SystemHintOp_CHKFEAT => exact runOK2_true_of_ok (chkfeat_ok hi)
  | _ => exact runOK2_true_of_ok ⟨_, _, rfl⟩

/-- **D1167 `UserSysErrorCalls` (Row 235, `userSys` half)**: projected `ErrorCalls` for
`[.userSys]` under `ErrorCallQ` and `PartTakenTerm`. -/
theorem userSysErrorCalls
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    (W : Footprint) (r : State)
    (hWait : ∀ h, h = .SystemHintOp_ESB ∨ h = .SystemHintOp_WFE ∨ h = .SystemHintOp_WFI →
      ∀ u, ExecInvP W r u → ErrorCallQ u (.userSys (.hint h)) →
        RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
          ((Call.userSys (.hint h)).run u))
    (hZva : ∀ (t : BitVec 5) u, ExecInvP W r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.userSys (.dcZva t)).run u)) :
    ErrorCalls @ErrorCallQ W [.userSys] r @PartTakenTerm := by
  intro α a u hk hi hq
  cases a with
  | userSys op =>
    cases op with
    | read reg t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysRead_errorOK reg t hi⟩
    | write reg t =>
      have hw : reg.writable = true := hq.scope
      exact ⟨fun h => absurd trivial h, fun _ => userSysWrite_errorOK_of_writable reg t hw hi⟩
    | keyed row t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysKeyed_errorOK row t hi⟩
    | msrImm op1 crm op2 field operand =>
      exact ⟨fun h => absurd trivial h, fun _ => msrImm_errorOK op1 crm op2 field operand hi hq⟩
    | hint h =>
      exact ⟨fun hn => absurd trivial hn,
        fun _ => hint_errorOK h hi hq (fun hh => hWait h hh u hi hq)⟩
    | dcZva t =>
      exact ⟨fun _ => hZva t u hi hq, fun h => absurd h (by simp [PartTakenTerm])⟩
    | timedWait tw => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

/-- **D1167 `SysErrorCalls` (Row 235)**: projected `ErrorCalls` (with `ExecInvP W r`,
`fun v => projRegs v = projRegs r`, and `TakenRegs r`) for `[.sys, .userSys]` via
`PartTakenTerm`, proving `accessCheck`, `writePState`, `read`, `write`, `keyed`, `msrImm`, and
simple `hint`s directly, with residual handlers for `ESB`/`WFE`/`WFI`, `DC ZVA`, and general
`SysOp` dispatch (`instr`/`instrR`/`read`/`write`/`read128`/`write128`). -/
theorem sysErrorCalls
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    (W : Footprint) (r : State)
    (hWait : ∀ h, h = .SystemHintOp_ESB ∨ h = .SystemHintOp_WFE ∨ h = .SystemHintOp_WFI →
      ∀ u, ExecInvP W r u → ErrorCallQ u (.userSys (.hint h)) →
        RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
          ((Call.userSys (.hint h)).run u))
    (hZva : ∀ (t : BitVec 5) u, ExecInvP W r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.userSys (.dcZva t)).run u))
    (hSysRest : ∀ (op : SysOp) u,
      (∀ op0 op1 crn crm op2 rt dir, op ≠ .accessCheck op0 op1 crn crm op2 rt dir) →
      (∀ f o, op ≠ .writePState f o) →
      ExecInvP W r u → ErrorCallQ u (.sys op) →
      (¬ PartTakenTerm (Call.sys op) →
        RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
          ((Call.sys op).run u)) ∧
      (PartTakenTerm (Call.sys op) →
        RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
          ((Call.sys op).run u))) :
    ErrorCalls @ErrorCallQ W [.sys, .userSys] r @PartTakenTerm := by
  intro α a u hk hi hq
  cases a with
  | userSys op =>
    have hne : (Call.userSys op).kind = .userSys := by
      cases op <;> simp [Call.kind] at hk ⊢
    exact userSysErrorCalls W r hWait hZva (.userSys op) u (by simp [hne]) hi hq
  | sys op =>
    cases op with
    | accessCheck op0 op1 crn crm op2 rt dir =>
      exact ⟨fun _ => accessCheck_errorOK op0 op1 crn crm op2 rt dir hi,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | writePState field operand =>
      exact ⟨fun h => absurd trivial h, fun _ => writePState_errorOK field operand hi hq⟩
    | instr a b c d e t =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | instrR a b c d e t =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | instr128 a b c d e t t2 =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | read a b c d e t =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | write a b c d e t =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | read128 a b c d e t t2 =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
    | write128 a b c d e t t2 =>
      exact hSysRest _ u (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hi hq
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

/-- Apply the same dispatcher at the original footprint for its frame and at the
empty footprint for register agreement. Determinism identifies the two results. -/
theorem projectedSysStep
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {r u : State} (hi : ExecInvP W r u) {m : SailM Unit}
    (frame : StepOK (ExecInvW W r) (fun _ => True) (fun _ => True) (m u))
    (localRun : Trap024OK [] u (TakenRegs r) →
      Ps [] u (fun v => projRegs v = projRegs r) (TakenRegs r) m) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u) := by
  have h := localRun (trap024_takenRegs hi) u (execInvW_nil_self hi)
  generalize m u = res at frame h ⊢
  cases res with
  | ok _ v =>
    have eq : v.regs = u.regs := regs_eq_of_execInvW_nil h
    exact ⟨frame, by rw [eq]; exact hi.2⟩
  | error e v =>
    cases e with
    | User eu => exact h
    | _ => exact h

/-- Terminal system operations need only preserve the projection on errors. -/
theorem projectedTerminal {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    {m : SailM Unit}
    (h : ExecInvW [] u u →
      StepOK (ExecW u) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u) :=
  stepOK_to_runOK2_true (h (execInvW_nil_self hi))

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
