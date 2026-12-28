/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Card.Bridge.Cycle.Gb10Memory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Bridge.Cycle
open IsaWitness.Release.Export
open OSWitness.Deploy.LinuxMapAll
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State}

/-- GB10 deployment conditions suffice for the full S3 backing at entry.
The RAM domain covers walk bytes and translated data pages only. -/
theorem CtSignX.backedOfGb10 (x : CtSignX L a img F sk msg nd r k s)
    {ram : Nat → Prop}
    (inside : ∀ p, ram p → Gb10Ram.InRam p)
    (present : ∀ p, ram p → p ∈ (seeReset s).mem)
    (walk : WalkAllRamOn ram (seeReset s))
    (pages : PagesAllRamOn ram (seeReset s)) :
    DataMemoryBacked (seeReset s) := by
  have sys := x.system
  have low : (seeReset s).regs._PC.getLsbD 55 = false := by
    change s.regs._PC.getLsbD 55 = false
    rw [x.user.pc]
    exact sys.disjoint.env_pc_low
  exact (CertiFFI.Card.Bridge.Cycle.Gb10Memory.ofLinuxMapAll inside present (fun v _ => sys.cfgAt_total low v)
    sys.cfgUpper walk pages sys.rdd sys.os.software.e0pd1 sys.chip.nonSecure.1
    ⟨sys.run.el0,sys.run.aarch64,sys.chip.noAArch32Above,sys.chip.aa64el0⟩
    sys.featOff.1 sys.hostVhe sys.e0eZero).backed

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
