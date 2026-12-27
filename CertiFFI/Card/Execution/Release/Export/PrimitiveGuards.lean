/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.PrimitiveGuards
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.GuardActual
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Release.Export.UserSpAlignProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti

public noncomputable section
open IsaWitness.Release.Export.Primitive (exceptionCalls)
open IsaWitness.Release.Export.Access (AccessExit)
open IsaWitness.Release.Export.Faults (ErrorCallQ availableEL2 simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.ModelIface.Step.S3CallSub IsaWitness.Release.Export.Faults
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.Proof.Faults IsaWitness.Release.Instruction.Syndrome
namespace CertiFFI.Card.Execution.Release.Export.Primitive
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

open IsaWitness.Std.Cycle.Proof.S3V2Surge

theorem btiCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.branchTargetException] r @PartTakenTerm := by
  intro α a s hk
  exact exceptionCalls W r a s (by simp [List.mem_singleton.mp hk])

theorem alignCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.spAlignmentFault, .alignmentAbort] r @PartTakenTerm := by
  intro α a s hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact exceptionCalls W r a s (by rcases hk with h | h <;> simp [h])

theorem accessCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.fpAccessTrap, .systemAccessTrap] r @PartTakenTerm := by
  intro α a s hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact exceptionCalls W r a s (by rcases hk with h | h <;> simp [h])

end CertiFFI.Card.Execution.Release.Export.Primitive
