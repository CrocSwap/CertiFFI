/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryIndex

/-! Small controls for the raw cut. These are list examples, not deployment evidence. -/
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryIndexChecks
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Machine OSWitness.Deploy.MemLink OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

private def atomic : StepKind := .atomic (fun _ => False) (fun _ => False) (fun _ => False) none

/-- Repeated posts make the index, rather than a state search, decisive. -/
private def steps (s : State) : List RunStep :=
  [⟨0, false, .cycle, s, s⟩, ⟨0, false, atomic, s, s⟩, ⟨0, true, atomic, s, s⟩,
   ⟨0, false, .cycle, s, s⟩, ⟨0, true, atomic, s, s⟩]

example (s : State) : cycleIdx (steps s) 3 = 1 ∧ ownIdx 0 (steps s) 3 = 2 ∧
    (threadStates ((steps s).take 3) 0) = [s, s] ∧
    (threadStates ((steps s).drop 3) 0) = [s] ∧
    cycleIdx (steps s) (3 + 2) = 1 + cycleIdx ((steps s).drop 3) 2 ∧
    ownIdx 0 (steps s) (3 + 2) = 2 + ownIdx 0 ((steps s).drop 3) 2 :=
  ⟨rfl, rfl, rfl, rfl, cycleIdx_add _ 3 2, ownIdx_add 0 _ 3 2⟩

/-- Both environment actions change the record. Taking the last own post
at either end would give the wrong record. -/
example : let ks := [0, 0, 1, 2, 2, 3]
    (ks.take 4).getLast? = some 2 ∧ (ks.drop 3)[0]? = some 2 ∧
    (ks.drop 3).getLast? = some 3 ∧ ks[2]? ≠ (ks.drop 3)[0]? ∧
    ks[4]? ≠ (ks.drop 3).getLast? := by
  let ks := [0, 0, 1, 2, 2, 3]
  have h := records_cut (ks := ks) (j := 3) (k := 2) rfl
  exact ⟨h.1, h.2.1, h.2.2, by decide, by decide⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryIndexChecks
