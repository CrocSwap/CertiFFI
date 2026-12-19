/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

public noncomputable section
open Sail
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

/-- An actual direct or retried execution with its path to the final state. -/
@[expose] def ReachedError (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (s t : State) : Prop :=
  ∃ f x drawn w r, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (u : State),
    ReachExec s f x drawn w ∧ ExecForm real inv w x r d cs ∧
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) ∧
    projRegs r = projRegs s ∧
    ((∃ e, (cs.prog real d.fields).run r = .error (.User e) u ∧
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true ∧ ExecW x u ∧ projRegs t = projRegs u) ∨
    ((cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t))

end CertiFFI.Card.Execution.Release.Export.Faults
