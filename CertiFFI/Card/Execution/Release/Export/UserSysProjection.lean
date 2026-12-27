/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.HintProjection
public import CertiFFI.Card.Execution.Release.Export.ZvaProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

public noncomputable section
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Release.Export.Faults

open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

theorem nmiDisabled {W : Footprint} {r : State} (gap : GapCtx fullInventory W r) :
    featureAt r.regs .FEAT_NMI = false := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := gap.reach
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    s3V2Facts_of_remaining fullInstance rfl
  unfold featureAt
  rw [(facts.reachExec_execInv H reach).2.2.2]
  exact H.intCfg.2.1

/-- All user system calls, requiring the decoded ESB configuration only on ESB. -/
theorem userSysScoped {W : Footprint} {r : State} (gap : GapCtx fullInventory W r) :
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W r u a) W [.userSys] r @PartTakenTerm := by
  intro α a u hk hi q
  obtain ⟨hq, hs⟩ := q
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
      exact ⟨fun h => absurd trivial h, fun _ => allHints_errorOK hi (nmiDisabled gap) h hq hs⟩
    | dcZva t =>
      exact ⟨fun _ => userZva_errorOK gap hi t, fun h => absurd h (by simp [PartTakenTerm])⟩
    | timedWait tw => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem userSysProjected {W : Footprint} {r : State} (gap : GapCtx fullInventory W r)
    (esb : EsbCallFacts r.regs) (avoid : EsbAvoid W) :
    ErrorCalls @ErrorCallQ W [.userSys] r @PartTakenTerm :=
  fun a u hk hi hq => userSysScoped gap a u hk hi ⟨hq, .inr ⟨esb, avoid⟩⟩

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
