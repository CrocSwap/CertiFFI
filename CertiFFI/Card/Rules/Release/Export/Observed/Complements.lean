/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Complements
public import CertiFFI.Card.Rules.Release.Export.Observed.VisibleRows
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User.Lanes
namespace CertiFFI.Card.Rules.Release.Observed
open IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
public section

theorem aliases :
    (operands .indexed 0xf8626822 []).xs = [] ∧
    (operands .pair 0xa9401421 []).xs = [5] ∧
    (operands .rmw 0xf8220022 []).xs = [] ∧
    (operands .restored 0xc8a17c22 []).xs = [] ∧
    (operands .scalar 0xf940003f []).xs = [] := by decide +kernel

end
end CertiFFI.Card.Rules.Release.Observed
