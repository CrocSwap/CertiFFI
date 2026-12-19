/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.EntryFlagsCycle
public import CertiFFI.Card.Execution.Release.Export.HintCase
public import CertiFFI.Card.Execution.Release.Export.IntegerCasesClosed

public section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.SysCensusRest
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes CertiFFI.Card.Execution.Release.Export.IntegerCasesClosed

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

/-- Recover the exact projection on every ordinary syndrome, including undefined exits. -/
theorem CaseExit.ordinary {op : Form} {p : Prog} (casesAt : CaseExit s w op p x r) (u : State) :
    (∀ e, p.run r = .error (.User e) u → (IsUNDEFINED e || IsUNPREDICTABLE e) = true →
      ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u → u.regs.PSTATE.EL ≠ 0#2 →
      CycleEpilogueReady u ∧
      (Boundary.cycleSvcWord s = none → ¬fpTrapExit u →
        ((Boundary.entryEsr u).toNat >>> 26) % 64 ≠ 0x24 ∨ op ∉ formsStructureLoads →
        projRegs u = projRegs r)) := by
  refine ⟨(casesAt u).1, fun bad nz => ?_⟩
  obtain ⟨ready, post⟩ := (casesAt u).2 bad nz
  refine ⟨ready, fun noSvc noFp noLane => ?_⟩
  rcases post with same | ⟨svc, _⟩ | ⟨_, fp, _⟩ | ⟨_, load, ec, _⟩
  · exact same
  · exact (svc noSvc).elim
  · exact (noFp fp).elim
  · exact (noLane.elim (fun ne => ne ec) (fun ne => ne load)).elim

omit [SailReal.Laws real] in
/-- If exact projection fails, exhibit the actual exceptional call and the allowed change.
There is no excluded form or premise about which instructions are reached. -/
theorem CaseCensus.projection (all : CaseCensus real inv s) :
    OtherFormRegs real inv s ∨
    ∃ f x dr w r, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (u : State),
      ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) ∧
      (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2 ∧ CycleEpilogueReady u ∧ projRegs u ≠ projRegs r ∧
      ((Boundary.cycleSvcWord s ≠ none ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 21 ∧
        {projRegs u with pc := (projRegs u).pc - 4#64} = projRegs r) ∨
       (Boundary.cycleSvcWord s = none ∧ fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u)) ∨
       (Boundary.cycleSvcWord s = none ∧ d.form ∈ formsStructureLoads ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧
        LaneFault (structureTargets w) (projRegs r) u)) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro absent f x dr w r d cs reach form args u
  obtain ⟨undef, taken⟩ := all f x dr w r d cs reach form args u
  refine ⟨undef, fun run nz => ?_⟩
  obtain ⟨ready, result⟩ := taken run nz
  refine ⟨ready, Classical.byContradiction fun diff => ?_⟩
  exact absent ⟨f, x, dr, w, r, d, cs, u, reach, form, args, run, nz, ready, diff,
    result.resolve_left diff⟩

end CertiFFI.Card.Execution.Release.Export.Faults
