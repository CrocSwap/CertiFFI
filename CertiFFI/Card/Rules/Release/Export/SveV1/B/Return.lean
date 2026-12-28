/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.B.Return
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.Release.Export.SveV1.S.FinishControlFacts

open IsaWitness.Std.SveV1 (storeFinishControlFull)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open Sail ArmFull ArmFull.Functions UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem byteTags (s t : State) : t.tags = s.tags := Subsingleton.elim _ _

end CertiFFI.Card.Rules.Std.SveV1
