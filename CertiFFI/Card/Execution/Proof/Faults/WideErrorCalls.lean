/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Faults.WideErrorCalls
public import IsaWitness.Release.Export.Defs.WideCallKinds
public import IsaWitness.Release.Export.Proof.Effects.FaultRunFacts
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class

open IsaWitness.Release.Export.Proof.Faults (wideCallKinds)
@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `WideErrorCalls` — projected `ErrorCalls` for LS64 calls (Row 248) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

open IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- None of the LS64 wide memory calls are terminal under `PartTakenTerm`. -/
theorem wide_not_partTakenTerm {α : Type} (a : Call α) (hk : a.kind ∈ wideCallKinds) :
    ¬ PartTakenTerm a := by
  cases a with
  | mem op =>
    cases op <;> simp [Call.kind, Mem.Call.kind, wideCallKinds, PartTakenTerm] at hk ⊢
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hk
  | _ => simp [Call.kind, wideCallKinds] at hk

end CertiFFI.Card.Execution.Proof.Faults
