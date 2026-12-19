/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions
public import IsaWitness.Cycle.Export.InstructionData.RunConditions
public import IsaWitness.Cycle.Export.InstructionData.ErrorQuietDefs
public import IsaWitness.Cycle.Export.InstructionData.RegisterProjectionDefs

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
open IsaWitness.Std.Exception
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Effects
namespace CertiFFI.Card.Execution.Release.Export.FormErrorProj
set_option autoImplicit false

/-- What a taken primitive must deliver for an observable exception. -/
def TakenRegs (r u : State) : Prop :=
  u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r

/-- Per-form sufficient conditions. The initial invariant, safe draws and argument scope come
from the cycle and inventory. -/
def FormErrorFacts (r : State) (p : Prog) : Prop :=
  ∃ (W : Footprint) (ws : List Loc) (ks : List CallKind) (rs : List RaiseKind)
    (term : ∀ {α : Type}, Call α → Prop),
    W.Pairwise Exception.Disj ∧ (∀ l ∈ ws, l ∈ W) ∧ (∀ l ∈ ws, l ∈ s3DataLocs) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → ¬ term a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((a.run : SailM α) u)) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → term a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((a.run : SailM α) u)) ∧
    (∀ e : exception, RaiseKind.of e ∈ rs → AllowedExc e ∧ IsExceptionTaken e = false) ∧
    IsaWitness.Cycle.Proof.User.Effects.Prog.ErrorQuiet
      (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @term p ∧
    p.Writes ws ∧ p.Calls ks ∧ p.Raises rs ∧ p.FramesOK

end CertiFFI.Card.Execution.Release.Export.FormErrorProj
