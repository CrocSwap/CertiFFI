/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleFrameBase
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.ActualFetch
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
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
open IsaWitness.Release.Export.Assumptions.RunPremises
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
namespace CertiFFI.Card.Rules.Release.Export.Svc64
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

open IsaWitness.Cycle.Proof.User IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
theorem pollRegisters77 {real : Type} [SailReal real] {s t : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (chip : ChipPremises s) (os : OsMaintainedPremises s) (run : RunPremises s c acc)
    (cy : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (blocked : ¬ ∃ req p u, cycleDraws s = .ok req p ∧
      TakePendingInterrupts req p = .ok false u) :
    projRegs t = projRegs s := by
  have H := fetchHyp chip os run
  have irq : IsaWitness.ModelIface.Arch.S3Interrupt.Facts := inferInstance
  have sync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts := inferInstance
  obtain ⟨req,u,draw⟩ := cycleDraws_ok s os.debugOff
  have eq := cycleDraws_state draw
  subst u
  obtain ⟨live,nmi,tme,ras⟩ := chip.intCfg
  rcases irq.takePendingInterrupts_transported_arch s req H.exec.1.user os.debugOff
      live nmi tme ras (sync.edscrOk_of_off s os.debugOff) with
      ⟨v,pass,_⟩ | ⟨v,target,rec,off,taken,_,hel,helT,hrec,noFar,_⟩
  · exact (blocked ⟨req,s,v,draw,pass⟩).elim
  have ok := topLevelOfInterrupt (real := real) os.debugOff draw taken
  rw [cy] at ok
  cases ok
  obtain ⟨entry, el, record, offset, ctx, quiet, actual, z, _⟩ :=
    IsaWitness.ModelIface.Arch.S3Interrupt.takePending_cut H.exec.1.user os.debugOff
      live nmi tme ras taken
  have low :=
    IsaWitness.Std.Exception.takeException_vlow_iesb el record _ offset entry ctx quiet _ _ actual
  have out : InterruptOutcome (ExceptionClass.ofException rec.exceptype) s t :=
    ⟨target,rec,_,off,hel,rfl,helT,hrec,fun hf => by rw [noFar] at hf; cases hf⟩
  obtain ⟨_,_,_,saved,_⟩ := hrec
  exact projRegs_of_interrupt run.el0 run.aarch64 out
    (fun i => by rw [low i,z]) (by rw [helT,saved])

#print axioms pollRegisters77
end CertiFFI.Card.Rules.Release.Export.Svc64
