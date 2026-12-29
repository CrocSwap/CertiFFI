/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim

/-! Definitions only. What a model may look at beside the described memory. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std
set_option autoImplicit false

/-- The numbers in x0 to x7 at the call. A model that gets these, and not the state, can't read anything else in the machine. -/
abbrev Args := Fin 8 → BitVec 64
def argsOf (s : State) : Args := fun r => Claim.arg 64 s r

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
