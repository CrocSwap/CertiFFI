/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- The scratch registers carrying limb-derived values before step `k`: `x8 … x14` always (the
caller's values there are not assumed equal), and `x0` from step 34 on (`lsr x0, x8, #63`). -/
def secretGpr (k i : Nat) : Bool := (8 ≤ i && i ≤ 14) || (34 ≤ k && i = 0)

/-- The public-set filter before step `k`: drop the secret general-purpose registers. -/
def ltbKeep (k : Nat) : Loc → Bool
  | .gpr i => !secretGpr k i.val
  | _ => true

/-- Public registers before step `k` (`InGuardedPage` added: the fetch writes it from the public
walk, so it is equal in both runs after each fetch). -/
noncomputable def ltbPub (k : Nat) : List Loc :=
  (cyclePubP ++ [Loc.bBool .InGuardedPage]).filter (ltbKeep k)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
