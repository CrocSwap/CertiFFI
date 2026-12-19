/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherChecked
public import CertiFFI.Card.Execution.Release.Export.Breakpoint
public import CertiFFI.Card.Execution.Release.Export.SupervisorCase
public import CertiFFI.Card.Execution.Release.Export.TimedCase

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000


open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open CertiFFI.Card.Execution.Release.Export.SysCensusRest
open CertiFFI.Card.Execution.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes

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

omit [SailReal.Laws real] in
theorem entryStatus (h : EntryOffsetFP s t ∨ StructureEntry real inv s t) :
    (projRegs t).fpStatus = (projRegs s).fpStatus ∨
      (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) := by
  rcases h with (⟨k, _, eq, _⟩ | trap) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    eq, _, _, _, _, agree, _⟩
  · have status := congrArg UserRegs.fpStatus eq
    exact .inl status
  · exact .inr trap
  · rw [eq]
    exact .inl (congrArg UserRegs.fpStatus agree.1).symm

omit [SailReal.Laws real] in
theorem entryStatusChanged (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (changed : (projRegs t).fpStatus ≠ (projRegs s).fpStatus) :
    Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧
    {projRegs t with fpStatus := (projRegs s).fpStatus} = projRegs s ∧
    ∃ mask : BitVec 64, mask ≠ 0#64 ∧ mask &&& ~~~0x9F#64 = 0#64 ∧
      (projRegs t).fpStatus = (projRegs s).fpStatus ||| mask := by
  obtain ⟨other, trap, eq, m, sub, flags⟩ := (entryStatus h).resolve_left changed
  refine ⟨other, trap, eq, m, ?_, sub, flags⟩
  intro zero
  exact changed (by simpa [zero] using flags)

end CertiFFI.Card.Execution.Release.Export.Faults
