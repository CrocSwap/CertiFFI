/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.IntegerCases
public import CertiFFI.Card.Execution.Release.Export.PrimitiveGuards
public import CertiFFI.Card.Execution.Release.Export.DirectExit
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L2 (`#244` `IntegerCases`): Sail-closed integer forms fault-case projection -/

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults CertiFFI.Card.Execution.Release.Export.Primitive
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.IntegerCasesClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- **D1227 `IntegerCases` (Row 244)**: combines checked add/sub, logic, and integer witnesses
with concretely discharged `simpleCalls` and `directEntry` for every reached form in
`integerForms`, with zero undischarged `simple`/`rest` premises and zero `Facts` typeclasses. -/
theorem integerForms_exit_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (hmem : d.form ∈ integerForms)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True)) (u : State) :
    (∀ e, (cs.prog real d.fields).run r = .error (.User e) u →
        (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs r) ∧
      ((cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u →
        u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r) :=
  exit_of_faultCase H directEntry reach form args
    (.inr (checkedIntegerForms.faultCase H reach form hmem (simpleCalls _ _))) u

/-- Whole-inventory `OtherFormRegs` over `integerForms`, completely closed down to Sail. -/
theorem integerForms_otherRegs_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ integerForms) : OtherFormRegs real inv s := by
  intro sF sX drawn w r d cs reach form args u
  exact integerForms_exit_closed H reach form (covered d.form d.witness d.inInv) args u

end CertiFFI.Card.Execution.Release.Export.IntegerCasesClosed
end
