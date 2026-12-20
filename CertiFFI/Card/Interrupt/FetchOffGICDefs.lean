/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

/-!
# `Card.Interrupt.FetchOffGICDefs`: the fetch-off-GIC predicate (definition only)

`FetchOffGIC s` is the body of IsaWitness `Origins.NoGICFetch s s.regs._PC`
(introduced at IsaWitness 0c044fd85, not at this repository's pin), stated
here unfolded. Kept apart from its lemmas (`Card.Interrupt.FetchNoGIC`) so
that `Card.Interrupt.Step` can mention it without an import cycle (D2785).
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.FetchNoGIC
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- Every successful alternative of the EL0 fetch translation at the state's
PC has a physical address outside the GIC window. -/
def FetchOffGIC (s : State) : Prop :=
  ∀ c, cfgAt s s.regs._PC = some c →
    ∀ alt ∈ (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        pa >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat

end CertiFFI.Card.Interrupt.FetchNoGIC
end
