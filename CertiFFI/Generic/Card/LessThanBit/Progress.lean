/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.CardNoRetryG
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.SvebRetArm
public import IsaWitness.Release.Export.DrawsPure
/-!
# CertiFFI.Generic.Card.LessThanBit.Progress

D2f (surge): progress at every body PC of the LessThanBit card, with the oracle
`Q s := QuietPend s.regs` (no physical interrupt pending; virtual interrupts not routed to EL0's
view: `QuietPoll.QuietPend`, a named OPEN environment fact). At body index `k` the card's own
`Ready k (seeReset s)` gives the S3 bundle, the code word (`fetchWord?`), PC alignment and the
`Site`. The word's arm gives `FormRunOkAt`: `regArm` for the 30 register forms, with the shape
data of the card's `Steps`; `ldp_arm` at k = 0, 1, 12, 15; `ret_arm` at k = 34. Then
`progress_of_codeG` gives a user cycle. The return address is outside the body (`hout`), so the
final branch of `LineI` is never in the region.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Generic.Card.LessThanBit.Progress
open CertiFFI.Generic.Card.LessThanBit

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

/-- Arm of word 2 (register form). -/
theorem arm2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 2 u) : FormRunOkAt real inv u (words 2) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 2)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) rfl u (words 2) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩))
    _ ((⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 3 (register form). -/
theorem arm3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 3 u) : FormRunOkAt real inv u (words 3) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 3)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) rfl u (words 3) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩)
    _ ((⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 4 (register form). -/
theorem arm4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 4 u) : FormRunOkAt real inv u (words 4) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 4)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 4) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 5 (register form). -/
theorem arm5 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 5 u) : FormRunOkAt real inv u (words 5) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 5)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) rfl u (words 5) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩))
    _ ((⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 6 (register form). -/
theorem arm6 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 6 u) : FormRunOkAt real inv u (words 6) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 6)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) rfl u (words 6) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩))
    _ ((⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 7 (register form). -/
theorem arm7 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 7 u) : FormRunOkAt real inv u (words 7) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 7)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 7) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 8 (register form). -/
theorem arm8 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 8 u) : FormRunOkAt real inv u (words 8) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 8)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) rfl u (words 8) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩)
    _ ((⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 9 (register form). -/
theorem arm9 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 9 u) : FormRunOkAt real inv u (words 9) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 9)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 9) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    _ ((⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 10 (register form). -/
theorem arm10 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 10 u) : FormRunOkAt real inv u (words 10) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 10)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) rfl u (words 10) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩)
    _ ((⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 11 (register form). -/
theorem arm11 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 11 u) : FormRunOkAt real inv u (words 11) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 11)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) rfl u (words 11) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 13 (register form). -/
theorem arm13 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 13 u) : FormRunOkAt real inv u (words 13) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 13)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 13) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    _ ((⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 14 (register form). -/
theorem arm14 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 14 u) : FormRunOkAt real inv u (words 14) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 14)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 14) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 16 (register form). -/
theorem arm16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 16 u) : FormRunOkAt real inv u (words 16) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 16)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 16) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 17 (register form). -/
theorem arm17 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 17 u) : FormRunOkAt real inv u (words 17) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 17)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) rfl u (words 17) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩)
    _ ((⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 18 (register form). -/
theorem arm18 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 18 u) : FormRunOkAt real inv u (words 18) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 18)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) rfl u (words 18) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 19 (register form). -/
theorem arm19 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 19 u) : FormRunOkAt real inv u (words 19) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 19)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 19) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩))
    _ ((⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 20 (register form). -/
theorem arm20 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 20 u) : FormRunOkAt real inv u (words 20) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 20)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) rfl u (words 20) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    _ ((⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 21 (register form). -/
theorem arm21 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 21 u) : FormRunOkAt real inv u (words 21) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 21)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) rfl u (words 21) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 22 (register form). -/
theorem arm22 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 22 u) : FormRunOkAt real inv u (words 22) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 22)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 22) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 23 (register form). -/
theorem arm23 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 23 u) : FormRunOkAt real inv u (words 23) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 23)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 23) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 24 (register form). -/
theorem arm24 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 24 u) : FormRunOkAt real inv u (words 24) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 24)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) rfl u (words 24) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩)
    _ ((⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 25 (register form). -/
theorem arm25 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 25 u) : FormRunOkAt real inv u (words 25) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 25)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 25) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 26 (register form). -/
theorem arm26 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 26 u) : FormRunOkAt real inv u (words 26) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 26)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) rfl u (words 26) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 27 (register form). -/
theorem arm27 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 27 u) : FormRunOkAt real inv u (words 27) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 27)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 27) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩))
    _ ((⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 28 (register form). -/
theorem arm28 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 28 u) : FormRunOkAt real inv u (words 28) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 28)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) rfl u (words 28) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    _ ((⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (fun r => (addSub_hW _ _ (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 29 (register form). -/
theorem arm29 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 29 u) : FormRunOkAt real inv u (words 29) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 29)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) rfl u (words 29) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    _ ((⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 30 (register form). -/
theorem arm30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 30 u) : FormRunOkAt real inv u (words 30) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 30)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 30) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩))
    _ ((⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 31 (register form). -/
theorem arm31 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 31 u) : FormRunOkAt real inv u (words 31) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 31)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) rfl u (words 31) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 32 (register form). -/
theorem arm32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 32 u) : FormRunOkAt real inv u (words 32) := by
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 32)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) rfl u (words 32) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    _ ((⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)) (by decide +kernel)
    (kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (fun r => (logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- Arm of word 33 (register form). -/
theorem arm33 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) {c0 : Translate.Cfg}
    {acc : AccessDescriptor} (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 33 u) : FormRunOkAt real inv u (words 33) := by
  have hm : (IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).isSome = true := (by decide +kernel)
  have hb : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn (words 33)) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := hsite
  exact IsaWitness.Release.Export.CardRegArm.regArm I hI H.invCanon _
    (IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data) rfl u (words 33) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.Bitfield.writeResult false true U.ux ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).1 ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).2)
    _ (U.ux) (by decide +kernel)
    (kit_guardedCases_shape _ _ _ _ _ (by decide +kernel) _ _ _ (kit_bitfield_prog _ _ _ (by decide +kernel) hm) real)
    (fun r => (ubfm_hW _ _ r).2.2)
    (fun sF sX drawn reach s' hs' => hb _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-- **D2f.** Progress at every body PC under `QuietPend`. -/
theorem progress (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (base ret : BitVec 64)
    (Fin : State → Prop) (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hout : ¬ InLine base 35 ret) :
    StepProgG (UserCycle real inv)
      (LineI base 35 ret (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0) Fin)
      (InLine base 35) (fun s => QuietPend s.regs) := by
  intro pc s hin _ hR hq
  have hpure : (Undef.model ModelGen.AccessDescriptor).Pure :=
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
  refine hR.elim (fun h => ?_) (fun h => absurd (h.1 ▸ hin) hout)
  obtain ⟨k, hk, -, -, hready⟩ := h
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := hready
  have hIn : IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  have hq' : QuietPend (seeReset s).regs := hq
  have go : FormRunOkAt real inv (seeReset s) (words k) → NonRaiserWord (words k) = true →
      ∃ t, UserCycle real inv s t := fun hok hnr =>
    progress_of_codeG I hI H hcs hWR hRS hq' (words k) hw sc hok hnr
  clear hw
  revert hsite go
  match k, hk with
  | 0, _ => intro hsite go; exact go (ldp_arm I hI hS4 H (words 0) (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩)) (by decide +kernel)
  | 1, _ => intro hsite go; exact go (ldp_arm I hI hS4 H (words 1) (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩)) (by decide +kernel)
  | 2, _ => intro hsite go; exact go (arm2 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 3, _ => intro hsite go; exact go (arm3 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 4, _ => intro hsite go; exact go (arm4 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 5, _ => intro hsite go; exact go (arm5 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 6, _ => intro hsite go; exact go (arm6 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 7, _ => intro hsite go; exact go (arm7 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 8, _ => intro hsite go; exact go (arm8 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 9, _ => intro hsite go; exact go (arm9 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 10, _ => intro hsite go; exact go (arm10 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 11, _ => intro hsite go; exact go (arm11 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 12, _ => intro hsite go; exact go (ldp_arm I hI hS4 H (words 12) (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩)) (by decide +kernel)
  | 13, _ => intro hsite go; exact go (arm13 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 14, _ => intro hsite go; exact go (arm14 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 15, _ => intro hsite go; exact go (ldp_arm I hI hS4 H (words 15) (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩)) (by decide +kernel)
  | 16, _ => intro hsite go; exact go (arm16 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 17, _ => intro hsite go; exact go (arm17 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 18, _ => intro hsite go; exact go (arm18 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 19, _ => intro hsite go; exact go (arm19 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 20, _ => intro hsite go; exact go (arm20 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 21, _ => intro hsite go; exact go (arm21 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 22, _ => intro hsite go; exact go (arm22 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 23, _ => intro hsite go; exact go (arm23 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 24, _ => intro hsite go; exact go (arm24 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 25, _ => intro hsite go; exact go (arm25 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 26, _ => intro hsite go; exact go (arm26 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 27, _ => intro hsite go; exact go (arm27 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 28, _ => intro hsite go; exact go (arm28 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 29, _ => intro hsite go; exact go (arm29 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 30, _ => intro hsite go; exact go (arm30 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 31, _ => intro hsite go; exact go (arm31 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 32, _ => intro hsite go; exact go (arm32 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 33, _ => intro hsite go; exact go (arm33 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite) (by decide +kernel)
  | 34, _ => intro hsite go; exact go (ret_arm I hI H (words 34) (by decide +kernel) ⟨30#5⟩ (by decide +kernel)
        hsite.1) (by decide +kernel)
  | _ + 35, h => exact absurd h (by omega)

end CertiFFI.Generic.Card.LessThanBit.Progress
