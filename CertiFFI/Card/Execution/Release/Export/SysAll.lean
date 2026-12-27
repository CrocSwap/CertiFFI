/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SysAll
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.SysCensusRest
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.Release.Export.SysRegProjection
public import CertiFFI.Card.Execution.Release.Export.SysProjected
public import CertiFFI.Card.Execution.Release.Export.SysFormScope
public import IsaWitness.Release.Export.DispatchAtCall
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.SysCensusRest (systemSys systemSys_exit)
open IsaWitness.Release.Export.SysErrorCalls (cfgAtReach sysAtCall sysErrorCallsScoped)
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
public section
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- The instruction's actual call arguments discharge the scoped ESB condition
at every reached form under the existing chip/OS scope at cycle start. -/
theorem sysErrorCallsReached {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs) :
    let W := censusWritesFp d.witness
    (cs.prog real d.fields).CallArgs
      (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a) (fun _ => True) ∧
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a)
      W [.sys, .userSys] x @PartTakenTerm := by
  have H := l1CycleStart357S_toS3HypFullG start
  exact ⟨sysFormArgs start reach form,
    sysErrorCallsScoped (formGapCtx H reach form).1 (cfgAtReach H reach cfg)⟩

local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
open IsaWitness.Release.Export.SysCensusRest

/-- All six forms reaching the system dispatcher, using the existing chip/OS scope. -/
theorem systemSysActual {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs)
    (mem : d.form ∈ systemSys) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r drawn w d cs reach form
  exact systemSys_exit H reach form args mem
    (sysAtCall (formGapCtx H reach form).1 (cfgAtReach H reach cfg))

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
