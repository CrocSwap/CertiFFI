/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapRules

/-! What a function can say at its end about memory that is still its own, after a call that left blocks of the caller alone.
The claim asks for `StaysFor (own.leavesWith still)`: everything outside the library and the caller's blocks TOGETHER, also for a range that crosses the border of a block. Here is how that follows from ONE call: after NULL from
`realloc`, and after a helper with `.told` that took some of the blocks or none. Nothing is asked about the rights to the blocks: they may be blocks that the function only reads. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {own : Own} {h : History} {c : Call} {still : List (BitVec 64 × Nat)} {s : State}

theorem InBlocks.of_mem {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (hit : InBlocks bs q) : ∃ b ∈ bs, Claim.bytes b.1 b.2 q := hit

/-- NULL from `realloc`: all blocks of the caller are there as before, the old one too. -/
theorem Own.GoesOn.leaves_null {r : Nat} {z : Size} {al : Align} (goes : own.GoesOn h c (.system (.moves r z al))) (null : arg 64 c.back 0 = 0)
    (tidy : own.Tidy h) (within : own.Within h) (given : ∀ b ∈ still, ∀ q, Claim.bytes b.1 b.2 q → own.Block h b.1 q) :
    StaysFor (own.leavesWith still) c.first c.back := by
  rcases goes with ⟨_, _, stays, _⟩ | ⟨⟨m, new⟩, _⟩
  · refine stays.weaken fun q hit => ?_
    have lib : own.leaves q → ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q := fun l => l.imp_left fun no b => no (within q b)
    cases still with
    | nil => exact lib hit
    | cons b bs =>
      rcases hit with l | hit
      · exact lib l
      · obtain ⟨b', mem, inside⟩ := hit.of_mem
        obtain ⟨m, g, i⟩ := given b' mem q inside
        exact .inl (tidy.out _ m g q i)
  · exact absurd null new.some

/-- A helper that says itself which blocks it takes: all blocks of the caller that it did not take are there as before. -/
theorem Own.GoesOn.leaves_told {may : List Place} {align : Nat} (goes : own.GoesOn h c (.system (.told may align)))
    (tidy : own.Tidy h) (within : own.Within h) (due : own.OwesBlock h c.first (.system (.told may align)))
    (given : ∀ b ∈ still, b.1 ∉ c.dealt.gone ∧ ∀ q, Claim.bytes b.1 b.2 q → own.Block h b.1 q) :
    StaysFor (own.leavesWith still) c.first c.back := by
  obtain ⟨_, places, _, stays, _⟩ := goes
  refine stays.weaken fun q hit => ?_
  have lib : own.leaves q → (¬ own.bytes h q ∧ ¬ ∃ p ∈ c.dealt.gone, own.Block h p q) ∨ Claim.bytes own.errno 4 q := by
    refine fun l => l.imp_left fun no => ⟨fun b => no (within q b), ?_⟩
    rintro ⟨p, mem, k, g, i⟩
    obtain ⟨nz, x, mx, rfl⟩ := places p mem
    obtain ⟨m, g', inside⟩ := (due.1 x mx).resolve_left nz
    exact no (inside q (tidy.one _ _ _ g g' ▸ i))
  cases still with
  | nil => exact lib hit
  | cons b bs =>
    rcases hit with l | hit
    · exact lib l
    · obtain ⟨b', mem, inside⟩ := hit.of_mem
      obtain ⟨m, g, i⟩ := (given b' mem).2 q inside
      exact .inl ⟨tidy.out _ m g q i, fun ⟨p, gone, k, g', i'⟩ => tidy.apart _ m p k g g' (fun e => (given b' mem).1 (e ▸ gone)) q i i'⟩

/-- SMALL END 1. After NULL from `realloc`, a store over the border of the old block: it begins `before` bytes in front of the block, in memory that is not the library's, and ends in the block. Nothing is said about writing the block alone. -/
theorem Own.GoesOn.across_null {r before n m : Nat} {z : Size} {al : Align} (goes : own.GoesOn h c (.system (.moves r z al))) (null : arg 64 c.back 0 = 0)
    (tidy : own.Tidy h) (within : own.Within h) (block : own.given h (arg 64 c.first r) m) (fit : n ≤ m)
    (front : ∀ i < before, ¬ own.whole (arg 64 c.first r - BitVec.ofNat 64 before + BitVec.ofNat 64 i))
    (can : StoreAccess c.first (arg 64 c.first r - BitVec.ofNat 64 before) (before + n)) :
    StoreAccess c.back (arg 64 c.first r - BitVec.ofNat 64 before) (before + n) := by
  refine (goes.leaves_null (still := [(arg 64 c.first r, m)]) null tidy within ?_).write _ _ ?_ can
  · intro b mem q inside
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨m, block, inside⟩
  · intro j hj
    by_cases lt : j < before
    · exact .inl (.inl (front j lt))
    · refine .inr ⟨_, List.mem_singleton.mpr rfl, j - before, by show j - before < m; omega, ?_⟩
      have e : BitVec.ofNat 64 j = BitVec.ofNat 64 before + BitVec.ofNat 64 (j - before) := by rw [← BitVec.ofNat_add]; congr 1; omega
      show _ = arg 64 c.first r + BitVec.ofNat 64 (j - before)
      rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- SMALL END 2. Two blocks side by side that a helper might have taken and did not: a store over the border between them. -/
theorem Own.GoesOn.across_told {may : List Place} {align m k : Nat} {p : BitVec 64} (goes : own.GoesOn h c (.system (.told may align)))
    (tidy : own.Tidy h) (within : own.Within h) (due : own.OwesBlock h c.first (.system (.told may align)))
    (first : own.given h p m) (second : own.given h (p + BitVec.ofNat 64 m) k)
    (left₁ : p ∉ c.dealt.gone) (left₂ : p + BitVec.ofNat 64 m ∉ c.dealt.gone) (can : StoreAccess c.first p (m + k)) : StoreAccess c.back p (m + k) := by
  refine (goes.leaves_told (still := [(p, m), (p + BitVec.ofNat 64 m, k)]) tidy within due ?_).write _ _ ?_ can
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨left₁, fun q inside => ⟨m, first, inside⟩⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨left₂, fun q inside => ⟨k, second, inside⟩⟩
  · intro j hj
    by_cases lt : j < m
    · exact .inr ⟨_, List.mem_cons_self, j, lt, rfl⟩
    · refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, j - m, by show j - m < k; omega, ?_⟩
      show p + BitVec.ofNat 64 j = p + BitVec.ofNat 64 m + BitVec.ofNat 64 (j - m)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
