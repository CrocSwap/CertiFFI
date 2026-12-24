/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1EntryY

/-! The one definition of "interrupted `n` times". -/

@[expose] public section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Standard
open IsaWitness.Std (State)
/-- The kernel's part of a run. Between the user's own steps `before` and `after` the steps are `n`
times: an interrupt arrives, the processor takes it to `e`. The entry step ends only when the kernel
has returned to user level: its final state has exception level 0. -/
def Interrupts (n : Nat) (before after : List V1ProcessFrame.Source) (xs : List RunStep)
    (os : List V1ProcessFrame.Source) : Prop :=
  (∃ es : List State, es.length = n ∧
    os = before ++ es.flatMap (fun e => [.environment, .entry e]) ++ after) ∧
  ∀ a ∈ List.zip xs os, ∀ e, a.2 = .entry e → a.1.post.regs.PSTATE.EL = 0#2
end CertiFFI.Card.Interrupt
