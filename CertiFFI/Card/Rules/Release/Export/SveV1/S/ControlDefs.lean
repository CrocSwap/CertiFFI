/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
open IsaWitness.Std

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std
open IsaWitness.Std.Translate
namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false

def St1bFaultMemory (va : BitVec 64) (acc : AccessDescriptor) (u t : State) : Prop :=
  ∃ c, cfgAt u va = some c ∧
    ∃ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.mem = applyUpdate c.ee u.mem alt.update ∧ t.tags = u.tags

end CertiFFI.Card.Rules.Std.SveV1
