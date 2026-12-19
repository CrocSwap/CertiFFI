/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryReady
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open IsaWitness.Std (State)
open OSWitness.Machine OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
set_option autoImplicit false

/-- Use an actual comparator cycle in the one-action list. Starting
the window at the successor or changing the action to an atomic step
blocks reuse of the cycle. There is no deployment assertion here. -/
example : ∃ t : State,
    let st : RunStep := ⟨0, false, .cycle, stK true, t⟩
    let other : RunStep := {st with kind := (.atomic (fun _ => False)
      (fun _ => False) (fun _ => False) none)}
    SailCycleV42 Rat st.pre st.post ∧ FramedSuccessor Rat 0 [st] 0 1 ∧
    ¬ FramedSuccessor Rat 0 [st] 1 1 ∧ ¬ FramedSuccessor Rat 0 [other] 0 1 := by
  obtain ⟨entry, _, _, _, t, _, _, raw⟩ := CT0EntryWitness.first_cycle_input
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, inv, _⟩ := entry.1
  refine ⟨t, ?_⟩
  intro st other
  refine ⟨raw.1, ?_, not_framed_at_entry _ _ _, ?_⟩
  · exact framed_of_ready (seq := [st]) (j := 0) (st := st) (main := 0) (i0 := 0)
      rfl rfl rfl rfl (Nat.zero_le _) (by decide) inv.2 raw.1 raw.2.2.2
  · rintro ⟨_, j, u, hj, _, _, kind, _⟩
    cases j with
    | zero =>
      cases hj
      cases kind
    | succ => contradiction

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
