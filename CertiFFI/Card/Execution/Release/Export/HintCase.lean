/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ClassCycle
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.HintOrder
public import IsaWitness.Release.Export.HintProjection
public import IsaWitness.Release.Export.SysEsbActual
public import IsaWitness.Release.Export.SysCensusRest
public import IsaWitness.Release.Export.Memory.Lanes.WaitProjection
public import IsaWitness.Release.Export.FaultVectorKit
public import IsaWitness.Release.Export.CheckedFpImm
public import CertiFFI.Card.Execution.Release.Export.WordScope357
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (CaseExit)
open IsaWitness.Release.Export.Proof.Effects (faultRun)
open IsaWitness.Release.Export.SystemCases (systemUserSys)
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open CertiFFI.Card.Execution.Release.Export.Host IsaWitness.Release.Export.SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa

open IsaWitness.Release.Export IsaWitness.Cycle.Proof.User.Syndrome CertiFFI.Card.Execution.Proof.Syndrome
open IsaWitness.ModelIface.Model
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem hintCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemUserSys) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start

  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have canon := H.invCanon _ _ d.inInv
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have safe := hF.drawsSafe_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have frames := hF.framesOk_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1

  obtain ⟨order,restrict⟩ := IsaWitness.Release.Export.HintOrder.checked h canon cs form.1 real d.fields
  have hq := ErrorOrder.quiet order.1 safe
  have init := (formGapCtx H reach form).2
  have esb := IsaWitness.Release.Export.SysEsb.actual_callArgs IsaWitness.Export.S4.s4_fetchInstr H reach form
  have args' := Prog.CallArgs.and (Prog.CallArgs.and scope (restrict _)) esb
  have hn : featureAt x.regs .FEAT_NMI = false := by
    unfold featureAt
    rw [(hF.reachExec_execInv H reach).2.2.2]
    exact H.intCfg.2.1
  have callsOK : ErrorCalls (fun {_} v a =>
      (ErrorCallQ v a ∧ IsaWitness.Release.Export.HintOrder.Only v a) ∧ EsbRunR W x v a) W
      d.witness.effects.calls x @PartTakenTerm := by
    intro α a v hk hi ha
    obtain ⟨⟨q,only⟩,hs⟩ := ha
    cases a with
    | exc e =>
      cases e with
      | branchTargetException =>
        exact IsaWitness.Release.Export.Primitive.simpleCalls W x _ v (List.mem_cons.mpr (.inl rfl)) hi q
      | _ => contradiction
    | userSys op =>
      cases op with
      | hint op =>
        exact ⟨fun h => absurd trivial h, fun _ => IsaWitness.Release.Export.SysErrorCalls.allHints_errorOK hi hn op q hs⟩
      | _ => contradiction
    | _ => contradiction
  have eq : projRegs r = projRegs x := projRegs_of_execInvP init
  have hrun := faultRun hd init hq sets (d.witness.effects.calls_ok cs form.1 real d.fields)
    allowed safe frames args' callsOK
  have hrun' : RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r)
      (fun v => v.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady v ∧ projRegs v = projRegs r)
      ((cs.prog real d.fields).run r) := by
    rw [eq]
    exact hrun

  have ex : ExactFormExit (cs.prog real d.fields) x r := exactFormExit_of_runOK2P hrun'
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ep,proj⟩ := (ex u).2 run nz
  exact ⟨ep,.inl proj⟩

end CertiFFI.Card.Execution.Memory.Lanes
