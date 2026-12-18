/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.ProfileCallOk
open IsaWitness.Std

open Sail ArmFull
set_option autoImplicit false

/-- `CycleAmbient` without `EDSCR` (its head): what a profiling call may write under `Debug.Off`. -/
def profileWs : List Loc := CycleAmbient.tail

end CertiFFI.Card.Rules.Release.Export.ProfileCallOk
