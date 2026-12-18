/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle

open IsaWitness.Std
namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The steps of the first `i` iterations. -/
def cost (body : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cost body i + body i

/-- **The loop rule** (D2286 Ph2). -/
structure LoopRule (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop) : Prop where
  positive : ∀ i, i < bound → 0 < body i
  ranking : ∀ i, i ≤ bound → ∀ s, Inv i s → variant s = bound - i
  progress : ∀ i, i < bound → ∀ s, Inv i s → Q s → ∃ t, RunG step (body i) s t
  iterate : ∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step (body i) s t → Inv (i + 1) t ∧ Q t
  frames : ∀ i, i < bound → ∀ s, Inv i s → Q s → ∀ m, m ≤ body i → ∀ t, RunG step m s t →
    Frame s t
  frameRefl : ∀ s, Frame s s
  frameTrans : ∀ a b c, Frame a b → Frame b c → Frame a c

end CertiFFI.Card.Rules.Release.Export.LineCert
