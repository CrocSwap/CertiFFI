/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserSplitPL
/-!
# Exports `Cycle.Interface.ProgramRunUserSplitPL`

Statements: `FormAvoidsOkPL`, `CycleKeepsUserSplitPL`, `CycleKeepsUserSplitPLWitness` (D1772.1 E1,
lawful carriers). Proved here: `FormAvoidsOkP → FormAvoidsOkPL`, so `CycleKeepsUserSplitPL`
implies `CycleKeepsUserSplitP` (`cycleKeepsUserSplitP_of_PL`; with `cycleKeepsUserSplit_of_P` also
`CycleKeepsUserSplit`), and the witnesses go the other way.
-/

@[expose] public section

open IsaWitness.Std.Cycle
open IsaWitness.Std
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

theorem formAvoidsOkPL_of_formAvoidsOkP {S : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls : List Loc} {w : BitVec 32}
    (h : FormAvoidsOkP S P inv ls w) : FormAvoidsOkPL S P inv ls w := by
  intro d hd
  obtain ⟨hw, hc⟩ := h d hd
  exact ⟨fun cs hcs real _ _ x => hw cs hcs real x, hc⟩

theorem cycleKeepsUserSplitP_of_PL {canon : InventoryWitnesses}
    {S Scall : ∀ {α : Type}, State → Call α → Prop} {Pcfg Pcall : State → Prop}
    {cfgLocs avoidLocs : List Loc}
    (h : CycleKeepsUserSplitPL canon S Scall Pcfg Pcall cfgLocs avoidLocs) :
    CycleKeepsUserSplitP canon S Scall Pcfg Pcall cfgLocs avoidLocs :=
  fun real _ _ inv s c acc t w sF h1 h2 h3 h4 h5 h6 h7 =>
    h real inv s c acc t w sF h1 h2 h3 h4 h5 h6 (formAvoidsOkPL_of_formAvoidsOkP h7)

theorem cycleKeepsUserSplitPLWitness_of {real : Type} [SailReal real]
    {canon : InventoryWitnesses} {S Scall : ∀ {α : Type}, State → Call α → Prop}
    {Pcfg Pcall : State → Prop} {avoidLocs : List Loc}
    (h : CycleKeepsUserSplitPWitness real canon S Scall Pcfg Pcall avoidLocs) :
    CycleKeepsUserSplitPLWitness real canon S Scall Pcfg Pcall avoidLocs := by
  obtain ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, formAvoidsOkPL_of_formAvoidsOkP h7, h8,
    h9⟩

end CertiFFI.Card.Rules.Std.Cycle
