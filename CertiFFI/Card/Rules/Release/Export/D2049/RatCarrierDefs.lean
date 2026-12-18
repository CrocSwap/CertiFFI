/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
open Sail Sail.SailReal

/-- WITNESS-ONLY real carrier: core `Rat` operations, `sqrt?` always `none`. -/
@[instance_reducible] def ratReal : SailReal Rat where
  ofInt n := (n : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  floor := Rat.floor
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  beq a b := decide (a = b)
  sqrt? _ := none
  powNat := ⟨fun x n => x ^ n, by
    intro x n
    induction n with
    | zero => simp [realNpowSpec]
    | succ n ih =>
      simpa only [realNpowSpec, Rat.pow_succ] using congrArg (fun y : Rat => y * x) ih⟩

end CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
