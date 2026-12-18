/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

public section

namespace CertiFFI.Card.Rules.Release.Export.ExcCallOk
open IsaWitness.Std

open IsaWitness.Std.Cycle.Proof

open Sail ArmFull
set_option autoImplicit false
public section

/-- The call-site context of the exception-shaped kinds: `entryTerminal`'s hypotheses without
`haveEL EL3` (no EL3 target here; an EL3 route brings its own `hasEL3` from the call scope). -/
@[expose] def ExcCtx (s : State) : Prop :=
  (Debug.Off s ∧ Debug.UserCtx s) ∧ ExecFrame s.regs

end
end CertiFFI.Card.Rules.Release.Export.ExcCallOk
