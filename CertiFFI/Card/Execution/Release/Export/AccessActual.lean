/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.AccessActual
public import CertiFFI.Card.Execution.Release.Export.GuardActual
public import CertiFFI.Card.Execution.Release.Export.CheckedFpFamilies
public import IsaWitness.Release.Export.CheckedCrypto
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (checkedCrypto checkedFpArithmetic checkedFpMoves checkedGprFp formsCrypto formsFpArithmetic formsFpMoves formsGprFp fpEntry trapProjection)
open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry)
open IsaWitness
open IsaWitness.Release
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : FpEntry := fpEntry

variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem AccessExit.toIntCore_actual (fmt : Format) (size : Convert.IntSize) (d : BitVec 5)
    (n : Fin 32) (unsigned : Bool) (mode : ToFixed.Rounding) (first last fraction : Nat) :
    AccessExit W x (Forms.ScalarFP.ToInt.programCore (real := real) fmt size d n unsigned mode
      first last fraction) :=
  IsaWitness.Release.Export.Access.AccessExit.toIntCore trapProjection fmt size d n unsigned mode first last fraction

theorem AccessExit.simdToFixed_actual (site : Nat) (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w) (fraction : Nat) (mode : ToFixed.Rounding)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdToFixed.programAt (real := real) site fmt g fraction mode unsigned d n) :=
  IsaWitness.Release.Export.Access.AccessExit.simdToFixed trapProjection site fmt g fraction mode unsigned d n

theorem checkedFpArithmetic_actual : CheckedAccess formsFpArithmetic :=
  checkedFpArithmetic trapProjection

theorem checkedFpMoves_actual : CheckedAccess formsFpMoves := checkedFpMoves trapProjection

theorem checkedGprFp_actual : CheckedAccess formsGprFp := checkedGprFp trapProjection

theorem checkedCrypto_actual : CheckedAccess formsCrypto := checkedCrypto trapProjection

end CertiFFI.Card.Execution.Release.Export.Access
