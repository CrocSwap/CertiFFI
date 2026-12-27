/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpProgramConversions
public import CertiFFI.Card.Execution.Release.Export.CheckedFpScalar

open IsaWitness.Release.Export.Access (AccessExit FpEntry FpStop TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkAdvSimd)
@[expose] public noncomputable section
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

theorem simdFromFixed [SailReal.Laws real] (site : Nat) (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w) (fraction : SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdFromFixed.programAt (real := real) site fmt g fraction unsigned d n) := by
  unfold SimdFromFixed.programAt
  apply checkAdvSimd tr
  apply of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro op
  apply IsaWitness.Release.Export.Access.FpStop.control.bump
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdFromFixed.laneProgram (real := real) fmt g fraction unsigned fpcr op d seed) := by
    unfold SimdFromFixed.laneProgram
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdFromFixed.stepProg SimdFromFixed.compute
      apply IsaWitness.Release.Export.Access.FpOnly.lower
      · apply FpOnly.integerToFloatAt
      · intro v; apply hnext
    · intro final; exact IsaWitness.Release.Export.Access.FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdFromFixed.resultProg (real := real) fmt g fraction unsigned fpcr op d b) := by
    unfold SimdFromFixed.resultProg
    split
    · exact IsaWitness.Release.Export.Access.FpStop.peek lanes
    · exact lanes _
  unfold SimdFromFixed.mergeProg
  intro x s hs e t hr
  split at hr
  · exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

theorem simdToFixed (site : Nat) (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w) (fraction : Nat) (mode : ToFixed.Rounding)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdToFixed.programAt (real := real) site fmt g fraction mode unsigned d n) :=
        by
  unfold SimdToFixed.programAt
  apply checkAdvSimd tr
  apply of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro op
  apply IsaWitness.Release.Export.Access.FpStop.control.bump
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdToFixed.laneProgram (real := real) fmt g fraction mode unsigned fpcr op d seed)
          := by
    unfold SimdToFixed.laneProgram
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdToFixed.stepProg
      apply IsaWitness.Release.Export.Access.FpOnly.lower
      · apply FpOnly.floatToIntegerScaled
      · intro v; apply hnext
    · intro final; exact IsaWitness.Release.Export.Access.FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdToFixed.resultProg (real := real) fmt g fraction mode unsigned fpcr op d b) := by
    unfold SimdToFixed.resultProg
    split
    · exact IsaWitness.Release.Export.Access.FpStop.peek lanes
    · exact lanes _
  unfold SimdToFixed.mergeProg
  intro x s hs e t hr
  split at hr
  · exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

end AccessExit

end CertiFFI.Card.Execution.Release.Export.Access
