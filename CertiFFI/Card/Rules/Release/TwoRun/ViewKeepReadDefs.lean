/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The EL0 data-read access. -/
abbrev rdAcc : Access := { fetch := false, read := true, write := false, aligned := true }

end CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
