/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Physical
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FetchHistory
public import CertiFFI.Card.Interrupt.OriginTop

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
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

/-- The architecture proof of the top-level instruction's event origins (D2842)
applies to the actual hardware trace with the observed memory. Its fetch
hypothesis is the step's own fetch-off-GIC fact. -/
theorem Physical.bind (h : Physical r D M C s) (core : OnCore s) :
    Live r D M C s := by
  apply h.live
  intro c isa controls tables fetch
  obtain ⟨_,chip⟩ := core
  obtain ⟨_,hw,_⟩ := isa
  have ctl := controls.2.origins chip controls.1
  obtain ⟨data,walk⟩ := machineTopOrigins hw ctl tables fetch
  exact ⟨data,walk⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
