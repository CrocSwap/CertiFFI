/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

public section
open IsaWitness.ModelIface.Model

open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1

open Ld1bBi Bytes

set_option autoImplicit false

@[expose] noncomputable def loadWalk (a : Fields) (vl : Nat) (r : Regs) (init : BitVec vl)
    (data : BitVec 8) (acc : AccessDescriptor) : Prog :=
  let mask := pValue (pg a) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
  transfer a mask init data acc (Bytes.base a.rn r)

end CertiFFI.Card.Rules.Std.SveV1
