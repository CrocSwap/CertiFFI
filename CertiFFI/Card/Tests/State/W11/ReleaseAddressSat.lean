/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.W11.ReadableStart
public import CertiFFI.Card.Tests.State.W11.W11ReadMap

public section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Release IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)

namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

/-- The mapped GB10 release start has four readable code bytes, disjoint descriptor
reads and injective EL0 read addresses modulo the top byte. -/
theorem release_address_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S fullInventory fullInventory s c acc ∧ CfgScope s ∧
      ReadDescDisjoint s ∧ ReadPAInjOn s (fun _ => True) ∧
      (∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) := by
  obtain ⟨_, c, acc, start, cfg, code, _, rfl⟩ := readable_start_sat
  obtain ⟨_, disjoint, _, inj, _, rfl⟩ := split_read_map_sat
  exact ⟨st, c, acc, start, cfg, disjoint, inj, code⟩

end CertiFFI.Card.Tests.State.W11
