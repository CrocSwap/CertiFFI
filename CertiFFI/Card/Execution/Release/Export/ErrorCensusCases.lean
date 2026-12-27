/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ErrorCensusCases
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.EntryFlagsCycle
public import CertiFFI.Card.Execution.Release.Export.HintCase
public import IsaWitness.Release.Export.IntegerCasesClosed

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (CaseExit exactToCase integerForms)
open IsaWitness.Release.Export.IntegerCasesClosed (integerForms_exit_closed)
open IsaWitness.Release.Export.SysCensusRest (systemSys)
open IsaWitness.Release.Export.SystemCases (systemUserSys)
public section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.SysCensusRest
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Export.IntegerCasesClosed

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- The six system-register forms are handled by their own register-access proof. -/
theorem errorCensusNonSys (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (outside : d.form ∉ systemSys) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases integer : d.form ∈ integerForms
  · exact exactToCase (integerForms_exit_closed (l1CycleStart357S_toS3HypFullG start)
      reach form integer args)
  by_cases hints : d.form ∈ systemUserSys
  · exact hintCase start reach form hints
  exact checkedDispatch start reach form hints outside

end CertiFFI.Card.Execution.Release.Export.Faults
