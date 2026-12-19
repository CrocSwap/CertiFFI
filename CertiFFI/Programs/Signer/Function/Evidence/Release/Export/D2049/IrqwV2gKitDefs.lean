/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpResDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundlesDefs
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3Undef
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2gKit
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness IsaWitness.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles Sail ArmFull
open CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-- The access of the witness fault: a GPR load, not LS64. -/
def acc0 : AccessDescriptor :=
  { (default : AccessDescriptor) with
    acctype := AccessType.AccessType_GPR
    ls64 := false }

/-- The witness fault: a stage-1 level-3 translation fault of `acc0`, no GPC fault. -/
def fault0 : FaultRecord :=
  { (default : FaultRecord) with
    statuscode := Fault.Fault_Translation
    access := acc0
    level := 3
    secondstage := false
    gpcf := { (default : GPCFRecord) with gpf := GPCF.GPCF_None } }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2gKit
