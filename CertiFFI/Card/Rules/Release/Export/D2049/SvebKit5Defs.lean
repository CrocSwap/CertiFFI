/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit5
set_option autoImplicit false
set_option linter.unusedVariables false

abbrev ret : BitVec 32 := 0xd65f03c0#32
abbrev ldr : BitVec 32 := 0xf9400020#32
abbrev add : BitVec 32 := 0x8b020020#32

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit5
