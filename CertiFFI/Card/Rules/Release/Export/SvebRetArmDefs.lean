/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b

set_option autoImplicit false

/-- The registers `ret` writes over `r` (the target address is fixed from the start registers). -/
def retWrite (addr : BitVec 64) (r : Regs) : Regs :=
  { r with _PC := addr, __BranchTaken := true }

end CertiFFI.Card.Rules.Release.Export.SvebM1b
