/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutOrder
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutReplay

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

theorem replayWrites_append (old : BitVec 64 → BitVec 8) (xs ys : List (BitVec 64 × BitVec 8))
    (q : BitVec 64) :
    replayWrites old (xs ++ ys) q = replayWrites (replayWrites old xs) ys q := by
  unfold replayWrites
  rw [lastWrite_split]
  cases lastWrite ys q <;> rfl

theorem replayWrites_fold (mem : Std.ExtHashMap Nat (BitVec 8))
    (ws : List (BitVec 64 × BitVec 8)) (q : BitVec 64) :
    (ws.foldl (fun m w => m.insert w.1.toNat w.2) mem).getD q.toNat 0 =
      replayWrites (fun a => mem.getD a.toNat 0) ws q := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    change _ = replayWrites _ ([w] ++ ws) q
    rw [replayWrites_append]
    congr 1
    funext a
    by_cases he : w.1 = a
    · subst a
      simp [replayWrites, lastWrite]
    · have hn : w.1.toNat ≠ a.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
      simp [Std.ExtHashMap.getD_insert, replayWrites, lastWrite, he, hn, Ne.symm hn]

/-- Directly matches the flat interpreter's fold. No distinctness or
no-wrap hypothesis is needed, even when an address is written repeatedly. -/
theorem replayWrites_store (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8))
    (q : BitVec 64) :
    ((List.range n).foldl (fun m i =>
      m.insert (va + BitVec.ofNat 64 i).toNat (v.extractLsb' (8 * i) 8)) s.mem).getD q.toNat 0 =
    replayWrites (fun a => s.mem.getD a.toNat 0) (byteWrites va (v.cast (Nat.mul_comm n 8)) n) q :=
      by
  rw [← replayWrites_fold, byteWrites, List.foldl_map]
  rfl

end CertiFFI.Card.Execution.Std.Leak
