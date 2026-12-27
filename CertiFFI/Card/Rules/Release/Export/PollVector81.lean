/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleFrameBase
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.VectorBits81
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
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
namespace CertiFFI.Card.Rules.Release.Export.Svc64
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

open IsaWitness.Cycle.Proof.User IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
theorem pollVector81 {real : Type} [SailReal real] {s t : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (chip : ChipPremises s) (os : OsMaintainedPremises s) (run : RunPremises s c acc)
    (cy : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (blocked : ¬ ∃ req p u, cycleDraws s = .ok req p ∧
      TakePendingInterrupts req p = .ok false u) :
    (t.regs._PC.extractLsb' 7 2 = 1#2 ∧ InterruptOutcome .irq s t) ∨
    (t.regs._PC.extractLsb' 7 2 = 2#2 ∧ InterruptOutcome .fiq s t) ∨
    (t.regs._PC.extractLsb' 7 2 = 3#2 ∧ InterruptOutcome .serror s t) := by
  have H := fetchHyp chip os run
  have sync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts := inferInstance
  obtain ⟨req,u,draw⟩ := cycleDraws_ok s os.debugOff
  have eq := cycleDraws_state draw
  subst u
  obtain ⟨live,nmi,tme,ras⟩ := chip.intCfg
  rcases IsaWitness.ModelIface.Arch.S3Interrupt.takePendingVector81 s req
      H.exec.1.user os.debugOff
      live nmi tme ras (sync.edscrOk_of_off s os.debugOff) with
      ⟨v,pass,_⟩ | ⟨v,target,rec,off,taken,kind,hel,helT,hrec,noFar,_⟩
  · exact (blocked ⟨req,s,v,draw,pass⟩).elim
  have ok := topLevelOfInterrupt (real := real) os.debugOff draw taken
  rw [cy] at ok
  cases ok
  have out : InterruptOutcome (ExceptionClass.ofException rec.exceptype) s t :=
    ⟨target,rec,_,off,hel,rfl,helT,hrec,fun hf => by rw [noFar] at hf; cases hf⟩
  have bits := IsaWitness.Std.Exception.receiptBits81 hrec
    (kind.imp And.right (Or.imp And.right And.right))
  rcases kind with ⟨ty,rfl⟩ | ⟨ty,rfl⟩ | ⟨ty,rfl⟩ <;> rw [ty] at out
  · exact .inl ⟨bits,out⟩
  · exact .inr (.inl ⟨bits,out⟩)
  exact .inr (.inr ⟨bits,out⟩)

#print axioms pollVector81
end CertiFFI.Card.Rules.Release.Export.Svc64
