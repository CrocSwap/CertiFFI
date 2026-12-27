/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.Observed.Exit
public import CertiFFI.Card.Execution.Release.Export.EntryCycleFull
public import CertiFFI.Card.Execution.Release.Export.AllStructureExit
public import CertiFFI.Card.Execution.Release.Export.ErrorCensusFull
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

theorem weakenFault {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault ts a u) : fault ts a u := by
  obtain ⟨pre,i,post,rfl,agree,ready,r,va,n,d,read,eq⟩ := h
  exact ⟨agree.mono (fun j hj => List.mem_append_left _ hj),
    ready,r,va,n,d,read,LaneAgree.of_eq eq⟩

omit [SailReal.Laws real] in
theorem weakenStructure (h : StructureEntry real inv s t) : structured real inv s t := by
  obtain ⟨none,ec,f,x,dr,w,r,u,d,cs,reach,form,ld,bad,nz,finish,eq,lanes⟩ := h
  exact ⟨none,.inl ec,f,x,dr,w,r,u,d,cs,reach,form,ld,bad,nz,finish,eq,weakenFault lanes⟩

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

theorem weakenCase {w : BitVec 32} {op : Form} {p : Prog} {x r : State}
    (h : CaseExit s w op p x r) : caseExit s w op p x r := by
  intro u
  refine ⟨(h u).1,fun bad nz => ?_⟩
  obtain ⟨ready,post⟩ := (h u).2 bad nz
  refine ⟨ready,?_⟩
  rcases post with eq | svc | fp | ⟨none,ld,ec,lanes⟩
  · exact .inl (.inl eq)
  · exact .inr (.inl svc)
  · exact .inr (.inr (.inl fp))
  · exact .inr (.inr (.inr ⟨none,ld,.inl ec,weakenFault lanes⟩))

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
