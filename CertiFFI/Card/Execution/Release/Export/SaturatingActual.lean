/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SaturatingExit
public import CertiFFI.Card.Execution.Release.Export.GuardActual
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (AccessExit)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.VectorArithmetic

namespace CertiFFI.Card.Execution.Release.Export.Access.AccessExit
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

variable {W : Footprint} {x : State}

theorem satStore_actual {w : Nat} (dst : Fin 32) (result : BitVec w × Bool) :
    AccessExit W x (SaturatingResult.store dst result) :=
  of_fpStop (CertiFFI.Card.Execution.Release.Export.Access.FpStop.of_returns (satStore_returns dst result))

theorem satProg_actual {w : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec w × Bool) :
    AccessExit W x (SaturatingResult.prog sites dst value) :=
  satProg trapProjection sites dst value

theorem satGuarded_actual {F : Type} {G : F → Type} {n : F → Nat}
    (geometry : (a : F) → Option (G a)) (dst : F → Fin 32)
    (sites : (a : F) → G a → List Nat)
    (value : (a : F) → G a → Regs → BitVec (n a) × Bool)
    (h : ∀ a g, Impl.SimdAccess.ReadsRegs Impl.VectorResult.reads (value a g)) (a : F) :
    AccessExit W x ((SaturatingResult.guardedExec geometry dst sites value h).prog a) :=
  satGuarded trapProjection geometry dst sites value h a

end CertiFFI.Card.Execution.Release.Export.Access.AccessExit
