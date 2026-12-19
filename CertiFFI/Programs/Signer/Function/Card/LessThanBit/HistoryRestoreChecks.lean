/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryRestore

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Machine OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Two synthetic environment actions after one own step. The first
changes the record. The second must restore it before the cut. -/
example (s : State) :
    let own : RunStep := ⟨0, false, .cycle, s, s⟩
    let env : RunStep := ⟨0, true, .atomic (fun _ => False) (fun _ => False)
      (fun _ => False) none, s, s⟩
    let seq := [own, env, env, own]
    SegStart 0 (seq.take 3) [0,1,2,1] (ownIdx 0 seq 3) (1 : Nat) ∧
    ¬ SegStart 0 (seq.take 3) [0,1,2,3] (ownIdx 0 seq 3) (3 : Nat) := by
  intro own env seq
  have allMain (i : Nat) (t : RunStep) (h : seq[i]? = some t) : t.n = 0 := by
    match i with
    | 0 | 1 | 2 | 3 => cases h; rfl
    | _ + 4 => contradiction
  have seg : EnvSeg seq 1 3 := by
    refine ⟨by decide, ?_⟩
    intro i t lo hi h
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> cases h <;> rfl
  have stop : 1 = 0 ∨ ∃ (i : Nat) (t : RunStep), 1 = i+1 ∧ seq[i]? = some t ∧ t.env = false :=
    .inr ⟨0, own, rfl, rfl, rfl⟩
  exact ⟨(cut_record_iff (seq := seq) (K := Nat) (ks := [0,1,2,1,1]) (k := 1) rfl allMain seg (by exact Nat.le_succ 3) stop).2 rfl,
    fun h => absurd ((cut_record_iff (seq := seq) (K := Nat) (ks := [0,1,2,3,3]) (k := 3) rfl allMain seg
      (by exact Nat.le_succ 3) stop).1 h) (by decide)⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
