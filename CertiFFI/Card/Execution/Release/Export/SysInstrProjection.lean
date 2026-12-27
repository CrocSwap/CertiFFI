/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.DcByVaProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Cycle.Export.S3SysCallsSub

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
public section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Cycle.Proof.S3V2.SysCalls IsaWitness.Cycle.Proof.S3V2.SysCallsSub
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry IsaWitness.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

theorem gcsDisabled {W : Footprint} {r : State} (gap : GapCtx fullInventory W r) :
    _get_SCR_EL3_Type_GCSEn (r.regs.bank_BitVec_64 .SCR_EL3) = 0#1 := by
  letI := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  exact (IsaWitness.Export.S3SysCallsSub.sysCallsSub fullInventory
    IsaWitness.Export.S4.s4_fetchInstr).gcsEn_zero gap

private theorem instrStep {W : Footprint} {x : State} {Iw E : State → Prop}
    (ram : DataMemoryBacked x) (mte : featureAt x.regs .FEAT_MTE2 = false)
    (block : ∀ v, ExecInvW W x v → ZeroBlockWellFormed v.regs)
    (weak : ∀ v, ExecInvW W x v → Iw v) (endEL0 : ∀ v, ExecInvW W x v → E v)
    (trap : Trap024OK W x E)
    (abort : ∀ v, ExecInvW W x v → ∀ t, CycleEpilogueReady t → projRegs t = projRegs v → E t)
    (hg : _get_SCR_EL3_Type_GCSEn (x.regs.bank_BitVec_64 .SCR_EL3) = 0#1)
    (a b c d e t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (imp : SysImpOut a c)
    (tz : SysTagZeroOut a b c d e) : Ps W x Iw E (AArch64_SysInstr a b c d e t) := by
  have dc (leaf : SysLeaf) (mem : leaf ∈ dcByVaLeaves) (el : BitVec 2) :=
    dcByVaStep ram weak trap abort leaf mem el (integer_subrange a 1 0) (integer_subrange b 2 0)
      (integer_subrange c 3 0) (integer_subrange e 2 0) (integer_subrange d 3 0) t ht
  have zero (el : BitVec 2) :=
    zvaStep (Iw := Iw) ram mte block trap abort el (integer_subrange a 1 0)
      (integer_subrange b 2 0) (integer_subrange c 3 0) (integer_subrange e 2 0)
      (integer_subrange d 3 0) t ht
  exact IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts.instr_step weak trap endEL0 hg
    a b c d e t ht imp
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    zero
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (not_gva_of_out tz)
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (not_gzva_of_out tz)

theorem instr_errorOK {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvP W r u)
    (a b c d e t : Int) (hq : ErrorCallQ u (.sys (.instr a b c d e t))) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.instr a b c d e t)).run u) := by
  have hs : SysScope (.instr a b c d e t) := hq.scope
  have scope : SysImpOut a c ∧ SysTagZeroOut a b c d e := hq.1.1.1
  have hg := gcsDisabled gap
  refine sysStepOfRuns hi (AArch64_SysInstr a b c d e t) ?_ ?_
  · obtain ⟨ram, mte, block⟩ := dcInputs gap
    exact fun tr => instrStep ram mte block (fun _ _ => trivial) (fun _ _ => trivial)
      tr (fun _ _ _ _ _ => trivial) hg a b c d e t hs.2.1 scope.1 scope.2
  · obtain ⟨ram, mte, block⟩ := dcAtCall gap hi
    have eq : r.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 := by
      have h := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
        (hi.1.1.2 (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
      simpa [Loc.copy] using h
    have preserved (v : State) (hv : ExecInvW [] u v) : projRegs v = projRegs r :=
      (projRegs_congr hv.2).trans (projRegs_of_execInvP hi)
    exact fun tr => instrStep ram mte block preserved (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne)
      tr (fun v hv _ ep he _ => ⟨ep, he.trans (preserved v hv)⟩)
      (eq ▸ hg) a b c d e t hs.2.1 scope.1 scope.2

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
