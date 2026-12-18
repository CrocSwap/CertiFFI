/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.ModelIface.Arch.Export.QuietPollDefs

@[expose] public section
open IsaWitness.ModelIface.Model

open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Std IsaWitness.Std.Cycle

open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- No interrupt becomes pending across a user cycle. OPEN environment hypothesis. -/
def QuietPendKept (real : Type) [SailReal real] (inv : InventoryWitnesses) : Prop :=
  OracleKeptG (UserCycle real inv) (fun s => QuietPend s.regs)

/-- **D2 (progress).** At each pc of the region, under the card's Ready/Site predicate `R pc s`
and no pending interrupt, a user cycle exists. -/
def ProgressQuiet (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (R : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → R pc s → QuietPend s.regs → ∃ t, UserCycle real inv s t

end CertiFFI.Card.Rules.Release.Export.CardProgress
end
