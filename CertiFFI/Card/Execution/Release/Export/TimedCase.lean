/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Memory.Lanes.WaitProjection
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit
public import CertiFFI.Card.Execution.Release.Export.CheckedFpImm
public import CertiFFI.Card.Execution.Release.Export.WordScope357
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultOrder nonDirect)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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

open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open CertiFFI.Card.Execution.Release.Export.Host CertiFFI.Card.Execution.Release.Export.SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa
namespace Wait


open IsaWitness.Forms.System.Missing11

theorem order (i : Bool) (rd : BitVec 5) : FaultOrder (timedWaitProg i rd) := by
  apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek
  intro timeout
  have wait : FaultOrder (.call (fun _ => .userSys (.timedWait
      (if i then .interrupt timeout else .event timeout))) (fun _ => .done)) :=
    IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => IsaWitness.Release.Export.Faults.FaultOrder.done)
  refine IsaWitness.Release.Export.Faults.FaultOrder.closed.test (IsaWitness.Release.Export.Faults.FaultOrder.choice ?_) wait
  intro b
  cases b
  · exact wait
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail

def Checked {op : Form} (wit : FormWitness op) : Prop :=
  wit.effects.calls = [.branchTargetException,.timedWait] ∧
  (∀ l ∈ waitStateLocsTW, l ∈ censusWritesFp wit) ∧ Quiet (censusWritesFp wit) ∧
  ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] y, FaultOrder (cs.prog real y)

theorem checked {op : Form} (h : op ∈ systemTimedWait)
    {wit : FormWitness op} (canon : fullInventory op = some wit) : Checked wit := by
  simp only [systemTimedWait,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · have table : fullInstance.data Wfet.form = some Wfet.data := rfl
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at canon
    split at canon
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans table)
      cases Option.some.inj canon
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change ∀ l ∈ waitStateLocsTW, l ∈ Loc.bInt .SEE :: waitStateLocsTW
        exact fun l hl => List.mem_cons_of_mem _ hl
      · change Quiet (Loc.bInt .SEE :: waitStateLocsTW)
        unfold Quiet
        decide +kernel
      refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases Wfet.body Wfet.form.seeIndex [] ?_
      exact fun b y => IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b (order false y.rd))
        (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
    · contradiction
  · have table : fullInstance.data Wfit.form = some Wfit.data := rfl
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at canon
    split at canon
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans table)
      cases Option.some.inj canon
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change ∀ l ∈ waitStateLocsTW, l ∈ Loc.bInt .SEE :: waitStateLocsTW
        exact fun l hl => List.mem_cons_of_mem _ hl
      · change Quiet (Loc.bInt .SEE :: waitStateLocsTW)
        unfold Quiet
        decide +kernel
      refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases Wfit.body Wfit.form.seeIndex [] ?_
      exact fun b y => IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b (order true y.rd))
        (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
    · contradiction

theorem calls {W : Footprint} (x : State)
    (dis : W.Pairwise Exception.Disj) (locs : ∀ l ∈ waitStateLocsTW, l ∈ W)
    (hd : Quiet W) :
    ErrorCalls @ErrorCallQ W [.branchTargetException,.timedWait] x @PartTakenTerm := by
  intro α a u hk hi q
  rcases List.mem_cons.mp hk with bti | htw
  · exact CertiFFI.Card.Execution.Release.Export.Primitive.simpleCalls W x a u
      (List.mem_cons.mpr (.inl bti)) hi q
  have eq := List.mem_singleton.mp htw
  cases a with
  | userSys op =>
    cases op with
    | timedWait tw => exact ⟨fun _ => timed dis locs hd hi tw, fun h => False.elim h⟩
    | _ => contradiction
  | mem op => cases op <;> contradiction
  | sys op => cases op <;> contradiction
  | exc op => cases op <;> contradiction
  | _ => contradiction

end Wait


variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem timedCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemTimedWait) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have dis := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1.2.2.2.1
  have args := scope357 (real := real) start f x r dr w d cs reach form
  obtain ⟨ks,locs,quiet,orders⟩ := Wait.checked h (H.invCanon _ _ d.inInv)
  obtain ⟨order,arg⟩ := orders cs form.1 real d.fields
  have ok : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm := by
    rw [ks]
    exact Wait.calls x dis locs quiet
  have ex := exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, ErrorOrder.quiet order safe, ok⟩)
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ep,proj⟩ := (ex u).2 run nz
  exact ⟨ep,.inl proj⟩

end CertiFFI.Card.Execution.Memory.Lanes
