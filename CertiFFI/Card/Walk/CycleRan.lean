/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Inverted

/-! Read a completed user cycle in its original inventory. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

variable {inv : InventoryWitnesses} {w : BitVec 32}

open ArmFull ArmFull.Functions in
theorem ranOfCycle {s t : State} (cycle : UserCycle Rat inv s t)
    (word : ∀ v f, __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64,v) f → v = w) :
    ∃ a e b d cs, Ran (inv := inv) s t w a e b d cs := by
  cases cycle.2.1 with
  | exc cls h => exact absurd h (cycle.2.2.1 cls)
  | instr v f a e b d cs form fetch reach run done _ =>
    cases word v f fetch
    exact ⟨a,e,b,d,cs,reach,form,run,done⟩

end CertiFFI.Card.Walk
end
