/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! The claim for interrupted calls uses the access plan that `planOf` makes from the instructions. A certificate holds for every plan. If the code
is loaded with any plan at all, it is loaded with this one, so nothing is asked of the caller that the certificate does not ask. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
set_option autoImplicit false

/-- One function whose instructions lie at distinct addresses below 2^55. For a function that reaches others the generated proof shows it. -/
def ownFits : List Code → Bool
  | [f] => Layout.fits (fun _ => f.pc) [f.text]
  | _ => false

theorem loaded_own : ∀ (fs : List Code), ownFits fs = true → ∀ (plan : AccessPlan) (E : Env), Loaded plan E fs → Loaded (planOf fs) E fs
  | [f], ok, _, _, h => ⟨h.code, Layout.selected (base := fun _ => f.pc) (width := fun _ => f.width) ok List.mem_cons_self, h.positive, h.valid⟩

end CertiFFI.Card.Entry.CallSafety.Claim
end
