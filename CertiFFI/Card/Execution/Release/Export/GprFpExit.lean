/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpProgramConversions
public import CertiFFI.Card.Execution.Release.Export.CheckedFpScalar

open IsaWitness.Release.Export.Access (AccessExit FpEntry TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkAdvSimd checkFpen)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

namespace AccessExit
variable {W : Footprint} {x : State} {real : Type} [SailReal real] (tr : TrapProjection)
include tr

theorem toIntCore (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : ToFixed.Rounding) (first last fraction : Nat) :
    AccessExit W x (Forms.ScalarFP.ToInt.programCore (real := real) fmt size d n unsigned mode
        first last fraction) := by
  unfold Forms.ScalarFP.ToInt.programCore
  exact checkFpen tr (of_fpStop (IsaWitness.Release.Export.Access.FpStop.peek fun fpcr => CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) fun _ =>
    FpProgram.stop (FpProgram.toIntTransfer (real := real) fmt size d n unsigned fpcr mode first
        last fraction)))

theorem fromInt [SailReal.Laws real] (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (n :
    BitVec 5)
    (unsigned : Bool) (first last : Nat) (fraction : Convert.Fraction size) :
    AccessExit W x (Convert.programAt (real := real) fmt size d n unsigned first last fraction) :=
        by
  unfold Convert.programAt
  exact checkFpen tr (of_fpStop (IsaWitness.Release.Export.Access.FpStop.peek fun fpcr => CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) fun merge =>
    FpProgram.stop (FpProgram.fromIntTransfer (real := real) fmt size d n unsigned merge fpcr
        first last fraction)))

theorem javascript (d : BitVec 5) (n : Fin 32) :
    AccessExit W x (JavaScriptToInt.program (real := real) d n) := by
  unfold JavaScriptToInt.program
  exact checkAdvSimd tr (of_fpStop (IsaWitness.Release.Export.Access.FpStop.peek fun fpcr => CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) fun _ =>
    FpProgram.stop (FpProgram.javascriptTransfer (real := real) d n fpcr)))

end AccessExit

end CertiFFI.Card.Execution.Release.Export.Access
