/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.RunConditions
public import CertiFFI.Card.Execution.Defs.TakenRegs
public import IsaWitness.Cycle.Export.InstructionData.RegisterProjectionDefs

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Faults IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Execution.Proof.Effects
set_option autoImplicit false

def ErrorCalls (Q : ∀ {α : Type}, State → Call α → Prop) (W : Footprint)
    (ks : List CallKind) (r : State) (term : ∀ {α : Type}, Call α → Prop) : Prop :=
  ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → Q u a →
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r)
      (TakenRegs r) ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r)
      (TakenRegs r) ((a.run : SailM α) u))

end CertiFFI.Card.Execution.Proof.Effects
