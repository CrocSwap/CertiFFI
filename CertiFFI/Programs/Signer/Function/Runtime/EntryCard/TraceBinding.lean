/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Physical
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FetchHistory
public import CertiFFI.Card.Interrupt.OriginInput

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Interrupt IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {s : State}

/-- The open architecture proof concerns the events of the top-level instruction.
It applies to the actual hardware trace with the observed memory. -/
theorem Physical.bind (h : Physical r D M C s) (core : OnCore s)
    (originTop : Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit)) :
    Live r D M C s := by
  apply h.live
  intro c isa controls tables _
  obtain ⟨_,chip⟩ := core
  obtain ⟨_,hw,_⟩ := isa
  have ctl := controls.2.origins chip controls.1
  have reg : OriginRegsEq c.start.regs (resetSeeV42 c.pre).regs := resetOriginRegs c.pre
  obtain ⟨data,walk⟩ := machineTop_hwISA_origins Rat (pre := c.pre) originTop hw reg ctl tables
  exact ⟨data,walk⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
