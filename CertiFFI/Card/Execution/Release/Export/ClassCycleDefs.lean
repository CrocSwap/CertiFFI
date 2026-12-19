/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.StructureOrderDefs

@[expose] public noncomputable section
open Sail
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
open IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

/-- The census at row 356 supplies the local outcome of the executed case, before SyncEnd. -/
def CaseExit (s : State) (w : BitVec 32) (f : Form) (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧
      (projRegs u = projRegs r ∨
       (Boundary.cycleSvcWord s ≠ none ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 21 ∧
        {projRegs u with pc := (projRegs u).pc - 4#64} = projRegs r) ∨
       (Boundary.cycleSvcWord s = none ∧ fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u)) ∨
       (Boundary.cycleSvcWord s = none ∧ f ∈ formsStructureLoads ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧ LaneFault (structureTargets w)
          (projRegs r) u)))

def CaseCensus (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w → ExecForm real inv w x r d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    CaseExit s w d.form (cs.prog real d.fields) x r

end CertiFFI.Card.Execution.Release.Export.Faults
