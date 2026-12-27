/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.StaticCycle
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherActual
public import CertiFFI.Card.Execution.Release.Export.PrimitiveGuards
public import CertiFFI.Card.Execution.Release.Export.CheckedFaultFamilies
public import IsaWitness.Release.Export.CheckedFpImm
public import IsaWitness.Release.Export.SveOrder
public import IsaWitness.Release.Export.DirectExitFacts
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (staticForms staticRegs staticScope)
open IsaWitness.Release.Export.Faults (CheckedFaults nonDirect simpleKinds)
@[expose] public noncomputable section
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Primitive
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User OSWitness.Deploy.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s result : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem staticCycle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (hCfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () result)
    (nz : result.regs.PSTATE.EL ≠ 0#2) : projRegs result = projRegs s := by
  have H := l1CycleStart357S_toS3HypFullG start
  exact otherCycle_actual IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    start hCfg wr (staticScope H covered) hc nz (staticRegs H covered)

end CertiFFI.Card.Execution.Release.Export.Faults
