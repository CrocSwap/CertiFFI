/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunchOff
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.T3N
set_option autoImplicit false
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch (launch)

/-- **The launch kernel record**, with stored (non-resident) content `st`. -/
abbrev k0 (st : VA → Option (BitVec 8)) (tid : Nat) : OSWitness.Linux.LinuxK :=
  { V1LaunchK.launchKFor launch tid with stored := st }

end CertiFFI.Programs.Signer.Function.Card.T3N
