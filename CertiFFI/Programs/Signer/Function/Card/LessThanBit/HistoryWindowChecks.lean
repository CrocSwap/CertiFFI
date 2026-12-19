/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow

/-! Position controls only. Neither an ISA cycle nor a Linux effect is assumed. -/
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindowChecks
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

private def steps (a b : State) : List RunStep :=
  [⟨0, false, .cycle, a, a⟩,
   ⟨0, true, .atomic (fun _ => False) (fun _ => False) (fun _ => False) none, a, b⟩,
   ⟨0, false, .cycle, b, a⟩]

private theorem main (a b : State) (j : Nat) (t : RunStep) (h : (steps a b)[j]? = some t) :
    t.n = 0 := by
  have mem := List.mem_of_getElem? h
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> rfl

private theorem middle (a b : State) : EnvSeg (steps a b) 1 2 := by
  refine ⟨by decide, ?_⟩
  intro m t lo hi h
  have : m = 1 := by omega
  subst m
  cases h
  rfl

example (a b : State) :
    SegEnds 0 a (steps a b) [0, 0, 1, 1] 0 0 a 0 a ∧
    SegEnds 0 a (steps a b) [0, 0, 1, 1] 1 0 a 1 b ∧
    ¬ SegStart 0 (steps a b) [0, 0, 1, 1] 1 1 ∧
    ¬ SegEnds 0 a (steps a b) [0, 0, 1, 1] 1 0 a 0 b := by
  have start : SegStart 0 (steps a b) [0, 0, 1, 1] 1 0 :=
    .inr ⟨0, _, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨.inl ⟨rfl, rfl, rfl, 0, _, ⟨by decide, by intros; omega⟩, rfl, rfl, rfl, rfl⟩,
    .inr ⟨0, 2, _, _, middle a b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Nat.zero_ne_one (History.segStart_unique start h), ?_⟩
  intro wrong
  obtain ⟨_, _, j, u, h, he, eq, hk, _⟩ := History.segEnds_positions (main a b) wrong
  have st : (steps a b)[2]? = some (⟨0, false, .cycle, b, a⟩ : RunStep) := rfl
  have := History.ownIdx_unique h (main a b _ _ h) he st rfl rfl eq
  subst j
  cases hk

/-- Keep the correct pre-action record but substitute the own post for
its pre-state. Repeated posts alone cannot detect this substitution. -/
example (a b : State) (diff : b ≠ a) :
    ¬ SegEnds 0 a (steps a b) [0, 0, 1, 1] 1 0 a 1 a := by
  intro wrong
  obtain ⟨_, _, j, u, h, he, eq, _, pre⟩ := History.segEnds_positions (main a b) wrong
  have st : (steps a b)[2]? = some (⟨0, false, .cycle, b, a⟩ : RunStep) := rfl
  have := History.ownIdx_unique h (main a b _ _ h) he st rfl rfl eq
  subst j
  cases Option.some.inj (h.symm.trans st)
  exact diff pre.symm

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindowChecks
