/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Transfer
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Actual

public import OSWitness.Standard.V1TraceShape
public import OSWitness.Standard.V1DeriveSail
public import CertiFFI.Card.Interrupt.FetchOffGICDefs
public import CertiFFI.Card.Interrupt.Entry.Actual
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Label)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false


open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l : LinuxK} {s t : State} {xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK}
  {ls : List (Option CycleObs × Source)}

/-- Whole-system adequacy requires coverage outside a first-return path as well. -/
theorem Inputs.adequate (h : Inputs r D M C P Config) (full : CycleCoverage M) :
    Adequate r.vvar r.vdso r.fa Rat D r.tidOf r.main M :=
  Seal.Paths.adequateOfSteps (r := r) C h.shape h.isa
    (adequateSail_of_shape_isa_mem Rat r.main M h.shape h.isa fun _ _ _ _ _ step =>
      readsLatest_of_cycle h.c2 step (h.single _ _ _ _ _ step)
        (full _ _ _ _ _ step).1 (full _ _ _ _ _ step).2) h.kernel h.source h.c2 h.single
    (fun a b c d e hit => (full a b c d e hit).1)
    (fun a b c d e hit => (full a b c d e hit).2)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
