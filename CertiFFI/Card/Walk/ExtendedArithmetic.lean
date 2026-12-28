/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.KitL1 (extraKept_setNZCV extraKept_writeDst gprVec gprVec_projRegs hWf_keep onGpr regForm_sp userNZCV writeDst_gpr writeDst_hW writeDst_kept)
open IsaWitness.Release.Export.SvebM1b (ExtraKept RegShape btiCases_shape extraKept_trans hfw_of_fetch kit_hend_of site_bti)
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
open IsaWitness.Forms.Impl.Forms.AddSubExtend
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv


open IsaWitness.Forms.Impl.Forms.AddSubImm (op64 op32 opnd2 cin writeDst setNZCV)
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64 rd32)

/-- Compute the result and NZCV from the public operand and carry operations. -/
def extResult (sub : Bool) (o : Operands) (m : Regs) : BitVec 64 × BitVec 4 :=
  if o.wide then
    let rhs := regValue (kind o.option) o.shift.toNat (rd64 o.Rm m)
    AddWithCarry (op64 o.Rn m) (opnd2 sub rhs) (cin sub)
  else
    let rhs := regValue (kind o.option) o.shift.toNat (rd32 o.Rm m)
    let v := AddWithCarry (op32 o.Rn m) (opnd2 sub rhs) (cin sub)
    (Sail.BitVec.zeroExtend v.1 64, v.2)

private theorem extWrite (flags sub : Bool) (o : Operands) (m : Regs) :
    writeResult flags sub o m =
      writeDst flags o.Rd (extResult sub o m).1
        (if flags then setNZCV (extResult sub o m).2 m else m) := rfl

/-- Extended arithmetic reads Rn = 31 from SP but treats Rm = 31 as zero. -/
def extendedValue (sub : Bool) (o : Operands) (g : Vector (BitVec 64) 31) (sp : BitVec 64) :=
  extResult sub o { onGpr g with SP_EL0 := sp }

private theorem extView (sub : Bool) (o : Operands) (m : State) :
    extResult sub o m.regs = extendedValue sub o (gprVec (projRegs m)) (projRegs m).sp := by
  rw [gprVec_projRegs]
  rfl

theorem addExtendGpr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Add.Fields)
    (cf : classifyForm w = some Add.form) (enc : Add.data.encode x = w)
    (good : bad (Add.operands x) = false) (dst : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (extendedValue false (Add.operands x) (gprVec (projRegs s))
        (projRegs s).sp).1 (userNZCV (projRegs s)) := by
  let o := Add.operands x
  have hw (m : Regs) := writeDst_hW false x.Rd (extResult false o m).1 m
  refine regForm r g _ Add.data rfl cf _ _ sites (writeResult false false o) (footprint false o) x enc
    (btiCases_shape (execSpec false false Add.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (extendedValue false o (gprVec u) u.sp).1) ?_
    userNZCV (hWf_keep _ (fun m => (hw m).2.2))
    (fun m => writeDst_kept false x.Rd (extResult false o m).1 m (.inl dst))
    (fun m => extraKept_writeDst false x.Rd (extResult false o m).1 m)
  · change execProg false false (Add.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m _
    rw [extWrite]
    rw [writeDst_gpr, extView]
    rfl

theorem subExtendGpr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Sub.Fields)
    (cf : classifyForm w = some Sub.form) (enc : Sub.data.encode x = w)
    (good : bad (Sub.operands x) = false) (dst : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (extendedValue true (Sub.operands x) (gprVec (projRegs s))
        (projRegs s).sp).1 (userNZCV (projRegs s)) := by
  let o := Sub.operands x
  have hw (m : Regs) := writeDst_hW false x.Rd (extResult true o m).1 m
  refine regForm r g _ Sub.data rfl cf _ _ sites (writeResult false true o) (footprint false o) x enc
    (btiCases_shape (execSpec false true Sub.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (extendedValue true o (gprVec u) u.sp).1) ?_
    userNZCV (hWf_keep _ (fun m => (hw m).2.2))
    (fun m => writeDst_kept false x.Rd (extResult true o m).1 m (.inl dst))
    (fun m => extraKept_writeDst false x.Rd (extResult true o m).1 m)
  · change execProg false true (Sub.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m _
    rw [extWrite]
    rw [writeDst_gpr, extView]
    rfl

theorem subsExtend {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Subs.Fields)
    (cf : classifyForm w = some Subs.form) (enc : Subs.data.encode x = w)
    (good : bad (Subs.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (extendedValue true (Subs.operands x) (gprVec (projRegs s))
        (projRegs s).sp).1 (extendedValue true (Subs.operands x) (gprVec (projRegs s))
        (projRegs s).sp).2 := by
  let o := Subs.operands x
  let flags := fun m => IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV (extResult true o m).2 m
  have hw (m : Regs) := writeDst_hW true o.Rd (extResult true o m).1 (flags m)
  refine regForm r g _ Subs.data rfl cf _ _ sites (writeResult true true o) (footprint true o) x enc
    (btiCases_shape (execSpec true true Subs.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (extendedValue true o (gprVec u) u.sp).1) ?_
    (fun u => (extendedValue true o (gprVec u) u.sp).2) ?_
    (fun m => writeDst_kept true x.Rd (extResult true o m).1 (flags m) (.inr rfl))
    (fun m => extraKept_trans (extraKept_setNZCV (extResult true o m).2 m)
      (extraKept_writeDst true x.Rd (extResult true o m).1 (flags m)))
  · change execProg true true (Subs.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m _
    rw [extWrite]
    rw [writeDst_gpr, extView]
    rfl
  · intro m _
    have h := (hw m.regs).2.2
    unfold flags at h
    rw [extWrite]
    simp only [ite_true]
    rw [h, extView]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem addsExtend {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Adds.Fields)
    (cf : classifyForm w = some Adds.form) (enc : Adds.data.encode x = w)
    (good : bad (Adds.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (extendedValue false (Adds.operands x) (gprVec (projRegs s))
        (projRegs s).sp).1 (extendedValue false (Adds.operands x) (gprVec (projRegs s))
        (projRegs s).sp).2 := by
  let o := Adds.operands x
  let flags := fun m => IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV (extResult false o m).2 m
  have hw (m : Regs) := writeDst_hW true o.Rd (extResult false o m).1 (flags m)
  refine regForm r g _ Adds.data rfl cf _ _ sites (writeResult true false o) (footprint true o) x enc
    (btiCases_shape (execSpec true false Adds.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (extendedValue false o (gprVec u) u.sp).1) ?_
    (fun u => (extendedValue false o (gprVec u) u.sp).2) ?_
    (fun m => writeDst_kept true x.Rd (extResult false o m).1 (flags m) (.inr rfl))
    (fun m => extraKept_trans (extraKept_setNZCV (extResult false o m).2 m)
      (extraKept_writeDst true x.Rd (extResult false o m).1 (flags m)))
  · change execProg true false (Adds.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m _
    rw [extWrite]
    rw [writeDst_gpr, extView]
    rfl
  · intro m _
    have h := (hw m.regs).2.2
    unfold flags at h
    rw [extWrite]
    simp only [ite_true]
    rw [h, extView]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem addExtendSp {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Add.Fields)
    (cf : classifyForm w = some Add.form) (enc : Add.data.encode x = w)
    (good : bad (Add.operands x) = false) (dst : ¬ x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      SpPost s t (extendedValue false (Add.operands x) (gprVec (projRegs s)) (projRegs s).sp).1 := by
  let o := Add.operands x
  let wr := writeResult false false o
  have prog : ∀ k ∈ Add.data.cases, RegShape Add.form.seeIndex [] sites wr
      (footprint false o) (k.prog Rat x) := by
    refine btiCases_shape (execSpec false false Add.operands) _ _ x _ _ _ ?_ Rat
    change execProg false false (Add.operands x) = _
    unfold execProg
    rw [good]
    rfl
  have hw (m : Regs) : (wr m)._PC = m._PC ∧
      Register.__BranchTaken.get (wr m) = Register.__BranchTaken.get m ∧
      (wr m).PSTATE.EL = m.PSTATE.EL := by
    have h := writeDst_hW false x.Rd (extResult false o m).1 m
    exact ⟨h.1, h.2.1, congrArg (·.EL) h.2.2⟩
  have hsp (m : State) (_ : m.regs.PSTATE.EL = 0#2) :
      (wr m.regs).SP_EL0 = (extendedValue false o (gprVec (projRegs m)) (projRegs m).sp).1 := by
    have hd : ¬ o.Rd.toNat < 31 := dst
    simp only [wr, extWrite, IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst, hd, ↓reduceDIte, Bool.false_eq_true,
      ↓reduceIte, extView]
  have hkeep (m : Regs) : (wr m).gpr = m.gpr ∧ (wr m).PSTATE = m.PSTATE ∧
      (wr m)._Z = m._Z ∧ (wr m).FPSR = m.FPSR ∧ ExtraKept m (wr m) := by
    have hd : ¬ o.Rd.toNat < 31 := dst
    refine ⟨?_, ?_, ?_, ?_, extraKept_writeDst false x.Rd (extResult false o m).1 m⟩ <;>
      simp only [wr, extWrite, IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst, hd, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c, a, q, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := IsaWitness.Release.Export.CardRegArm.regArm (real := Rat) I₀ rfl (fun _ _ h => h)
    Add.form Add.data rfl (seeReset s) w cf Add.form.seeIndex [] sites wr (footprint false o) x enc prog (fun m => (hw m).2.2)
    (fun f m d hr => site Add.form.seeIndex m ⟨f, d, hr⟩) IsaWitness.Export.S4.s4_fetchInstr H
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
    H cyc r.el w (hfw_of_fetch B.hfetch) Add.form Add.data rfl cf Add.form.seeIndex [] sites wr (footprint false o) x enc prog (site Add.form.seeIndex)
    hw (fun u => (extendedValue false o (gprVec u) u.sp).1)
    hsp hkeep hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hsp, hg, flags,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      H reach g.sep hm cfg⟩

theorem subExtendSp {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Sub.Fields)
    (cf : classifyForm w = some Sub.form) (enc : Sub.data.encode x = w)
    (good : bad (Sub.operands x) = false) (dst : ¬ x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      SpPost s t (extendedValue true (Sub.operands x) (gprVec (projRegs s)) (projRegs s).sp).1 := by
  let o := Sub.operands x
  let wr := writeResult false true o
  have prog : ∀ k ∈ Sub.data.cases, RegShape Sub.form.seeIndex [] sites wr
      (footprint false o) (k.prog Rat x) := by
    refine btiCases_shape (execSpec false true Sub.operands) _ _ x _ _ _ ?_ Rat
    change execProg false true (Sub.operands x) = _
    unfold execProg
    rw [good]
    rfl
  have hw (m : Regs) : (wr m)._PC = m._PC ∧
      Register.__BranchTaken.get (wr m) = Register.__BranchTaken.get m ∧
      (wr m).PSTATE.EL = m.PSTATE.EL := by
    have h := writeDst_hW false x.Rd (extResult true o m).1 m
    exact ⟨h.1, h.2.1, congrArg (·.EL) h.2.2⟩
  have hsp (m : State) (_ : m.regs.PSTATE.EL = 0#2) :
      (wr m.regs).SP_EL0 = (extendedValue true o (gprVec (projRegs m)) (projRegs m).sp).1 := by
    have hd : ¬ o.Rd.toNat < 31 := dst
    simp only [wr, extWrite, IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst, hd, ↓reduceDIte, Bool.false_eq_true,
      ↓reduceIte, extView]
  have hkeep (m : Regs) : (wr m).gpr = m.gpr ∧ (wr m).PSTATE = m.PSTATE ∧
      (wr m)._Z = m._Z ∧ (wr m).FPSR = m.FPSR ∧ ExtraKept m (wr m) := by
    have hd : ¬ o.Rd.toNat < 31 := dst
    refine ⟨?_, ?_, ?_, ?_, extraKept_writeDst false x.Rd (extResult true o m).1 m⟩ <;>
      simp only [wr, extWrite, IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst, hd, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c, a, q, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have arm := IsaWitness.Release.Export.CardRegArm.regArm (real := Rat) I₀ rfl (fun _ _ h => h)
    Sub.form Sub.data rfl (seeReset s) w cf Sub.form.seeIndex [] sites wr (footprint false o) x enc prog (fun m => (hw m).2.2)
    (fun f m d hr => site Sub.form.seeIndex m ⟨f, d, hr⟩) IsaWitness.Export.S4.s4_fetchInstr H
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
    H cyc r.el w (hfw_of_fetch B.hfetch) Sub.form Sub.data rfl cf Sub.form.seeIndex [] sites wr (footprint false o) x enc prog (site Sub.form.seeIndex)
    hw (fun u => (extendedValue true o (gprVec u) u.sp).1)
    hsp hkeep hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hsp, hg, flags,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      H reach g.sep hm cfg⟩

end CertiFFI.Card.Walk
end
