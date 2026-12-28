/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.CycleRows
public import IsaWitness.Release.Export.FormInventory
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.Observed.Exit
public import CertiFFI.Card.Execution.Release.Export.EntryCycleFull
public import CertiFFI.Card.Execution.Release.Export.AllStructureExit
public import CertiFFI.Card.Execution.Release.Export.ErrorCensusFull
open IsaWitness.Release.Observed (weakenCase weakenStructure)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Faults (CaseCensus CaseExit)
open IsaWitness.Release.Export.FormInventory
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Execution.Release.Export.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.Faults CertiFFI.Card.Execution.Release.Export.EntryCycleFull
namespace CertiFFI.Card.Rules.Release.Observed
open IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
public section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Exact model fact. The observed result is supplied separately to shownOther. -/
theorem row189Sail (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (noSvc : Boundary.cycleSvcWord s = none) :
    projRegs t = projRegs s ∨
      (fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨
      StructureEntry real fullInventory s t :=
  otherCycleRegs start cfg hc nz noSvc

theorem row189 (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (noSvc : Boundary.cycleSvcWord s = none) :
    other real fullInventory s t := by
  rcases row189Sail start cfg hc nz noSvc with eq | fp | st
  · exact .inl (.inl eq)
  · exact .inr (.inl fp)
  · exact .inr (.inr (weakenStructure st))

theorem row356Sail (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t :=
  entryAssembly start cfg hc nz

theorem row356 (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    entry real fullInventory s t := by
  obtain ⟨eq|st,pc⟩ := row356Sail start cfg hc nz
  · exact ⟨.inl eq,pc⟩
  · exact ⟨.inr ⟨st.1,.inr (.inr (weakenStructure st))⟩,pc⟩

theorem row214Sail (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) : CaseCensus real inv s := fullCaseCensus start cfg

theorem row214 (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) :
    ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x dr w → ExecForm real inv w x r d cs →
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
      caseExit s w d.form (cs.prog real d.fields) x r := by
  intro f x dr w r d cs reach form args
  exact weakenCase (row214Sail (real := real) start cfg f x dr w r d cs reach form args)

end
end CertiFFI.Card.Rules.Release.Observed
