/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
@[expose] public section
/-!
# D2049 joint witnesses for Lane CO memmodel exports, batch 6 (boss 084521)

`sameLoc_loc` of the MP and SWPA witness runs, each at a distinct write/read pair of one location
through the non-tag arm of `Cat.sameLoc` (the arm the consumers use; the tag arm is empty in both
runs, `the event tag bit reduces to false`): MP `STR x` (`ev0`) and `LDR x` (`ev3`); SWPA run `STR 0x100` (`ev1`) and
`LDR 0x100` (`ev7`).
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Std.MemModel.Conformance
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W6
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

section MP
open CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
theorem mp_sameLoc : ∃ (v : Variant) (a b : IsaWitness.Std.MemModel.Conformance.RunEv T), Cat.sameLoc v ex a b :=
  ⟨{}, ev0, ev3, .inl ⟨ev3, ⟨ev0, ⟨rfl, .inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩,
    (locRel_iff {} _ _).2 rfl⟩, ⟨rfl, .inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩⟩
end MP

section Conc
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
theorem conc_sameLoc : ∃ (v : Variant) (a b : IsaWitness.Std.MemModel.Conformance.RunEv T), Cat.sameLoc v ex a b :=
  ⟨{}, ev1, ev7, .inl ⟨ev7, ⟨ev1, ⟨rfl, .inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩,
    (locRel_iff {} _ _).2 rfl⟩, ⟨rfl, .inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩⟩
end Conc

end CertiFFI.Card.Rules.Release.Export.MemModelD2049W6
