/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegPair
public import CertiFFI.Card.Interrupt.Descriptor
public import IsaWitness.Release.Export.DrawsPure

/-! A pure value draw in two runs. Each run draws its own value. The draw advances only the
occurrence counter of its site, so registers and memory, and with them the relation between the
runs, are kept. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- A pure draw returns a value and changes neither registers nor memory. -/
theorem drawPure {α : Type} {u : Undef α} (pure : u.Pure) (site : Nat) (s : State) :
    ∃ v t, Replay.draw site u s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨v, eq⟩ := pure (.occ site (s.choiceOcc.getD site 0))
    { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
  exact ⟨v, { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) },
    eq, rfl, rfl⟩

variable {obs W : List Loc} {r₀ a₀ : Regs} {M : Memory → Memory → Prop}

/-- The draw obligation of a descriptor node: the actual run draws some descriptor of its own. -/
theorem drawn {α : Type} {u : Undef α} (pure : u.Pure) (site : Nat) {I : State → Prop}
    {G : Regs → Prop} (g : ∀ r, I r → G r.regs) :
    ∀ (r a : State) (v : α) (s : State), I r → Related obs W r₀ a₀ M r a →
      Replay.draw site u r = .ok v s →
      ∃ w a1, Replay.draw site u a = .ok w a1 ∧ Related obs W r₀ a₀ M s a1 ∧ a1.mem = a.mem ∧ G s.regs ∧ True := by
  intro r a v s inv rel eq
  obtain ⟨v', s', eq', regs, mem⟩ := drawPure pure site r
  rw [eq] at eq'
  injection eq' with _ es
  subst es
  obtain ⟨w, a1, eqa, regsa, mema⟩ := drawPure pure site a
  refine ⟨w, a1, eqa, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, mema, regs ▸ g r inv, trivial⟩
  · rw [regs, regsa]; exact rel.1.agree
  · rw [regs]; exact rel.1.left
  · rw [regsa]; exact rel.1.right
  · rw [regs, regsa]; exact rel.1.written
  · rw [mem, mema]; exact rel.2

/-- The access descriptor draw is pure. -/
theorem descriptorPure : (Undef.model .AccessDescriptor).Pure :=
  IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor

end CertiFFI.Card.Interrupt
end
