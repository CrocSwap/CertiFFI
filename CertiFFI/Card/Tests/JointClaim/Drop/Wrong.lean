/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Drop.Example
/-! What the claim refuses for `drop`. Each theorem says that one thing can't be shown which every proof of the wrong statement would have to show. -/
namespace CertiFFI.Card.Tests.Drop.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false
variable {m : header.Held} {v t u : State} {V : Bytes} {p q : BitVec 64} {record : Dealt}

theorem took (x0 : arg 64 v 0 = p) (ne : p ≠ 0#64) : header.took [⟨0, v, t, record⟩] = [p] := by
  show (if arg 64 v 0 = 0 then [] else [arg 64 v 0]) ++ [] = _
  rw [x0, List.append_nil]; exact ite_eq_right ne
/-- 1. The model says that the block is gone, but `release` was not called. -/
theorem gone_without_call : ¬ header.Tells (block m) [] u V [] [data m] := by
  rintro ⟨_, gone, _⟩
  have none : header.gone (block m) [] = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp [Header.took]
  rw [none] at gone
  exact absurd gone.length_eq (by simp)
/-- 2. `release` was called with the block, but the model doesn't say that the block is gone. -/
theorem call_not_told (x0 : arg 64 v 0 = data m) (ne : data m ≠ 0#64) : ¬ header.Tells (block m) [⟨0, v, t, record⟩] u V [] [] := by
  rintro ⟨_, gone, _⟩
  have one : header.gone (block m) [⟨0, v, t, record⟩] = [(data m, 0)] := by
    unfold Header.gone; rw [took x0 ne, show block m = [(data m, 0)] from ite_eq_right ne]; simp
  rw [one] at gone
  exact absurd gone.length_eq (by simp)
/-- 3. The model asks for a second call. After the one call of `drop` it does not allow the end. -/
def twice (c : header.Seen) (m : header.Held) : End header :=
  match c.replies with
  | [] | [_] => .asks ⟨0, Nat.zero_lt_one⟩ ([(data m).toNat], (), ⟨(), (), (), (), (), (), ()⟩)
  | _ => over [data m]
theorem two_calls (c : header.Seen) (r : Reply) (one : c.replies = [r]) (o : Gives header.answer header.vectors.result header.blocks header.arrays header.vars header.errno header.structs header.lists) (ats : List (Option Nat)) (gone : List (BitVec 64)) : ¬ exactly twice c m (.returns o ats gone) := by
  unfold exactly twice; rw [one]; nofun
/-- 4. A read of the block. Before the call its bytes may be used, if the statement says how many there are. -/
theorem before (all : List Memory.Area) (i : bytes p 16 q) : header.scope all [(p, 16)] [] q := .inr ⟨(p, 16), List.mem_singleton_self _, i⟩
/-- After the call no step of ours may read or write any of them. -/
theorem after (all : List Memory.Area) (x0 : arg 64 v 0 = p) (ne : p ≠ 0#64) (i : bytes p 16 q) : ¬ header.scope all [(p, 16)] [⟨0, v, t, record⟩] q := by
  have mine : header.mine [(p, 16)] [⟨0, v, t, record⟩] = [] := by
    show [] ++ [(p, 16)].filter (fun b => !(header.took [⟨0, v, t, record⟩]).contains b.1) = []
    rw [took x0 ne]; simp
  rintro (⟨_, no⟩ | no)
  · exact no ⟨_, List.mem_singleton_self _, i⟩
  · rw [mine] at no; obtain ⟨_, mem, _⟩ := no; cases mem
end CertiFFI.Card.Tests.Drop.Wrong
