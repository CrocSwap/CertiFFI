/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserSplitP
/-!
# Exports `Cycle.Interface.ProgramRunUserSplitP`

Statements: `FormAvoidsOkP`, `CycleKeepsUserSplitP`, `CycleKeepsUserSplitPWitness` (D1772.1 E1).
Proved here: `FormAvoidsOk → FormAvoidsOkP` (via `writes_ok`), so `CycleKeepsUserSplitP` implies
`CycleKeepsUserSplit` and `CycleKeepsUserSplitWitness` implies `CycleKeepsUserSplitPWitness`. The
M1a proof lands with P5.
-/

@[expose] public section

open IsaWitness.Std.Cycle
open IsaWitness.Std
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

theorem progSetsSat_of_writes {ws ls : List Loc}
    (hw : ∀ x ∈ ws, ∀ l ∈ ls, x.overlaps l = false) :
    ∀ {p : Prog}, p.Writes ws →
      ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) p := by
  intro p h
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun y hy l hl => hw y (hfp y hy) l hl) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem formAvoidsOkP_of_formAvoidsOk {S : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls : List Loc} {w : BitVec 32}
    (h : FormAvoidsOk S P inv ls w) : FormAvoidsOkP S P inv ls w := by
  intro d hd
  obtain ⟨hw, hc⟩ := h d hd
  exact ⟨fun cs hcs real _ x =>
    progSetsSat_of_writes hw (d.witness.effects.writes_ok cs hcs real x), hc⟩

theorem cycleKeepsUserSplit_of_P {canon : InventoryWitnesses}
    {S Scall : ∀ {α : Type}, State → Call α → Prop} {Pcfg Pcall : State → Prop}
    {cfgLocs avoidLocs : List Loc}
    (h : CycleKeepsUserSplitP canon S Scall Pcfg Pcall cfgLocs avoidLocs) :
    CycleKeepsUserSplit canon S Scall Pcfg Pcall cfgLocs avoidLocs :=
  fun real _ _ inv s c acc t w sF h1 h2 h3 h4 h5 h6 h7 =>
    h real inv s c acc t w sF h1 h2 h3 h4 h5 h6 (formAvoidsOkP_of_formAvoidsOk h7)

theorem cycleKeepsUserSplitPWitness_of {real : Type} [SailReal real] {canon : InventoryWitnesses}
    {S Scall : ∀ {α : Type}, State → Call α → Prop} {Pcfg Pcall : State → Prop}
    {avoidLocs : List Loc}
    (h : CycleKeepsUserSplitWitness real canon S Scall Pcfg Pcall avoidLocs) :
    CycleKeepsUserSplitPWitness real canon S Scall Pcfg Pcall avoidLocs := by
  obtain ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, formAvoidsOkP_of_formAvoidsOk h7, h8, h9⟩

end CertiFFI.Card.Rules.Std.Cycle
