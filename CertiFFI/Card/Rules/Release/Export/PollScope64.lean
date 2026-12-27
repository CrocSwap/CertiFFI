/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.SvcStart64
public import IsaWitness.Release.Export.UserSvePoll
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open OSWitness.Deploy.Execution.Svc64 (fetchHyp)
open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
public section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
namespace CertiFFI.Card.Rules.Release.Export.Svc64
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

theorem pollTrace {real : Type} [SailReal real] {s t : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (chip : ChipPremises s) (os : OsMaintainedPremises s) (run : RunPremises s c acc)
    (cy : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (blocked : ¬ ∃ req p u, cycleDraws s = .ok req p ∧
      TakePendingInterrupts req p = .ok false u) :
    Leak.dataVATraceV3 (Leak.eventDelta s t) = [] := by
  have H := fetchHyp chip os run
  have irq : IsaWitness.ModelIface.Arch.S3Interrupt.Facts := inferInstance
  have sync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts := inferInstance
  obtain ⟨req,u,draw⟩ := cycleDraws_ok s os.debugOff
  have eq := cycleDraws_state draw
  subst u
  obtain ⟨live,nmi,tme,ras⟩ := chip.intCfg
  rcases irq.takePendingInterrupts_transported_arch s req H.exec.1.user os.debugOff
      live nmi tme ras (sync.edscrOk_of_off s os.debugOff) with
      ⟨v,pass,_⟩ | ⟨v,_,_,_,taken,_⟩
  · exact (blocked ⟨req,s,v,draw,pass⟩).elim
  have ok := topLevelOfInterrupt (real := real) os.debugOff draw taken
  rw [cy] at ok
  cases ok
  exact (IsaWitness.ModelIface.Step.Cycle.L4.takePending_noDataV3 H.exec chip.intCfg taken).2.2

#print axioms pollTrace
end CertiFFI.Card.Rules.Release.Export.Svc64
