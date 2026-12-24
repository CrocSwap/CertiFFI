/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CoreFacts
public import CertiFFI.Card.Interrupt.Entry.OnCore

@[expose] public section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.Chip IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- Every core of the chip decides all these answers. An undecided feature makes this false. -/
def ChipReady (chip : ChipProfile) : Prop :=
  ∀ p ∈ claimRows, ∀ i, (chip.core i).implemented p.1 = some p.2

/-- Registers that match one core of a ready chip give the answers. -/
theorem coreFacts_of_ready {chip : ChipProfile} {r : Regs} (ready : ChipReady chip)
    (m : ∃ i, CoreMatches (chip.core i) r) : CoreFacts r := by
  obtain ⟨i, hc⟩ := m
  exact fun p hp => hc.2.2 p.1 p.2 (ready p hp i)

theorem gb10_ready : ChipReady GB10.gb10 := by
  unfold ChipReady
  decide +kernel

theorem OnCore.facts {s : State} (h : OnCore s) : CoreFacts s.regs :=
  coreFacts_of_ready (chip := GB10.gb10) gb10_ready h

end CertiFFI.Card.Interrupt.Entry
end
