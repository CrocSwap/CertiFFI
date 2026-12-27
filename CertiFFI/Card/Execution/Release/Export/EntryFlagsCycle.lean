/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.EntryFlagsCycle
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherChecked
public import CertiFFI.Card.Execution.Release.Export.Breakpoint
public import CertiFFI.Card.Execution.Release.Export.SupervisorCase
public import CertiFFI.Card.Execution.Release.Export.TimedCase

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Faults (CaseExit exactToCase)
open IsaWitness.Release.Export.Memory.Lanes (residualOther)
open IsaWitness.Release.Export.SysCensusRest (systemSys)
open IsaWitness.Release.Export.SystemCases (residualOther_split systemUserSys)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SysCensusRest
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes

theorem checkedDispatch (start : L1CycleStartPremises357S fullInventory inv s c acc)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (noUser : d.form ∉ systemUserSys) (noSys : d.form ∉ systemSys) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases sys : d.form ∈ residualOther
  · rcases residualOther_split _ sys with candidate | user | op | svc | timed
    · exact exactToCase (candidateExit start reach form candidate)
    · exact (noUser user).elim
    · exact (noSys op).elim
    · exact supervisorCase start reach form svc
    · exact timedCase start reach form timed
  exact structureOtherExit start reach form sys

theorem dispatchCycle (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      ∃ f x dr w r, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real fullInventory w x r d cs ∧
        (d.form ∈ systemUserSys ∨ d.form ∈ systemSys) ∧
        ¬ CaseExit s w d.form (cs.prog real d.fields) x r) ∧ EntryHostPC s t := by
  obtain ⟨result, host⟩ := fullCycle start cfg hc nz
  refine ⟨result.imp_right ?_, host⟩
  rintro ⟨a, b, draw, word, v, dec, branch, reach, form, _, _, _, bad⟩
  refine ⟨a, b, draw, word, v, dec, branch, reach, form, ?_, bad⟩
  exact Classical.or_iff_not_imp_left.mpr fun user =>
    Classical.byContradiction fun op => bad (checkedDispatch start reach form user op)

end CertiFFI.Card.Execution.Release.Export.Faults
