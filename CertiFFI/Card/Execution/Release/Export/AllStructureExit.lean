/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherChecked
public import CertiFFI.Card.Execution.Release.Export.SystemOtherExit

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Faults (CaseExit)
open IsaWitness.Release.Export.Memory.Lanes (residualOther)
@[expose] public noncomputable section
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

open IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

private theorem splitCase {op : Form} {p : Prog} (noSvc : Boundary.cycleSvcWord s = none)
    (ex : CaseExit s w op p x r) :
    Syndrome.FormExitFP p x r ∨
      (op ∈ formsStructureLoads ∧ ∃ u,
        p.run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (projRegs r) u ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) := by
  by_cases regular : Syndrome.FormExitFP p x r
  · exact .inl regular
  right
  apply Classical.byContradiction
  intro miss
  apply regular
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ready,out⟩ := (ex u).2 run nz
  refine ⟨ready,?_⟩
  rcases out with eq | ⟨svc,_⟩ | ⟨_,trap,proj⟩ | ⟨_,load,ec,fault⟩
  · exact .inl eq
  · exact (svc noSvc).elim
  · exact .inr ⟨trap,proj⟩
  exact (miss ⟨load,u,run,fault,ec⟩).elim

theorem allCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases sys : d.form ∈ residualOther
  · exact systemOtherExit start cfg reach form sys
  exact structureOtherExit start reach form sys

/-- Across all decoded forms, the only extra outcome is an actual structure-load abort. -/
theorem allStructureExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (noSvc : Boundary.cycleSvcWord s = none)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    Syndrome.FormExitFP (cs.prog real d.fields) x r ∨
      (d.form ∈ formsStructureLoads ∧ ∃ u,
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (projRegs r) u ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) :=
  splitCase noSvc (allCase start cfg reach form)

end CertiFFI.Card.Execution.Memory.Lanes
