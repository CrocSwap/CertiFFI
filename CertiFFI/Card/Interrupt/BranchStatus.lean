/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegPair
public import CertiFFI.Card.Interrupt.ReplayWrites

/-! An untouched branch type need not agree between executions.
A written branch type agrees with the reference by the setter rule. -/
public section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (BttNotReset)
set_option autoImplicit false
set_option maxRecDepth 20000

private theorem transfer {r a : Regs} (h : Agree [.field .Branchtypetaken] r a)
    (ok : BttNotReset r) : BttNotReset a := by
  have eq : r.Branchtypetaken = a.Branchtypetaken := by
    simpa only [Loc.copy] using congrArg Regs.Branchtypetaken (h _ (.head _))
  unfold BttNotReset
  rw [← eq]
  exact ok

theorem RegPair.notReset {obs : List Loc} {r₀ a₀ : Regs} {r a : State}
    (h : RegPair obs replayWrites r₀ a₀ r a)
    (entry : BttNotReset a₀) (ref : BttNotReset r.regs) : BttNotReset a.regs :=
  (h.written (.field .Branchtypetaken) (by decide +kernel)).elim
    (fun e => transfer e entry) (fun e => transfer e ref)

end CertiFFI.Card.Interrupt
end
