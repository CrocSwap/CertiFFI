/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.JointClaimTold
/-! # After a call of a function that hands out or takes back blocks by its own description
`HeapRest.callTells` in LibraryHeap hands on `Says.Fits`. Here is what follows from it and from `GoesOn` with `.told may align`.
  `Described.Deals.answer_back`  ONE answer of the model fits the registers, the memory, the new blocks and those that are gone
  `one_new`, `no_new`            how the library's memory has gone on: one new block, or none
  `not_given`, `still_given`     a block that is gone is no longer given out; every other one still is
  `ours_new`, `ours_still`       what a later call may take back
  `new_apart`                    the new block shares no byte with another one that is given out
The new block may stand at the address of one that is gone. No theorem here says that the two addresses differ.
For a function that names no place where it could take a block (`.told [] align`): `none_gone`, `no_block`, `one_block`, `Described.Deals.answer`. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {own : Own} {h : History} {c : Call} {align : Nat} {may : List Place} {p : BitVec 64} {n k : Nat}

/-! ## The library's memory -/
/-- One new block of `n` bytes at `p`: it came out of the library's memory or out of a block that is gone in this call, and all blocks that are not gone are still given out. -/
theorem Own.GoesOn.one_new (goes : own.GoesOn h c (.system (.told may align))) (one : c.dealt.new = [(p, n)]) :
    1 ≤ n ∧ ∃ m, own.New (c :: h) (fun q => own.bytes h q ∨ ∃ x ∈ c.dealt.gone, own.Block h x q) (fun p' j => own.given h p' j ∧ p' ∉ c.dealt.gone) c.back p n m (.every align) := by
  obtain ⟨_, _, ⟨bs, list, all⟩, _⟩ := goes
  rw [one] at list
  obtain ⟨⟨a, j, m⟩, rfl, e⟩ := List.map_eq_singleton_iff.mp list
  obtain ⟨rfl, rfl⟩ : a = p ∧ j = n := by simpa using e
  obtain ⟨some, pos, size, low, aligned, out, usable⟩ := all.each _ (List.mem_singleton.mpr rfl)
  refine ⟨pos, m, some, ⟨size, Nat.le_trans pos size, low⟩, aligned, fun q b => (out q b).1, fun q b => (out q b).2, fun q => (all.bytes q).trans ?_, fun p' k' => (all.given p' k').trans ?_, usable⟩
  · simp
  · simp [eq_comm]
/-- No new block: what is gone is the library's now, and all others are still given out. -/
theorem Own.GoesOn.no_new (goes : own.GoesOn h c (.system (.told may align))) (none : c.dealt.new = []) :
    (∀ q, own.bytes (c :: h) q ↔ own.bytes h q ∨ ∃ x ∈ c.dealt.gone, own.Block h x q) ∧ ∀ p' j, own.given (c :: h) p' j ↔ own.given h p' j ∧ p' ∉ c.dealt.gone := by
  obtain ⟨_, _, ⟨bs, list, all⟩, _⟩ := goes
  obtain rfl : bs = [] := by simpa [none] using list
  exact ⟨fun q => (all.bytes q).trans (by simp), fun p' j => (all.given p' j).trans (by simp)⟩

/-! ## Which blocks are given out -/
/-- A block that is gone, and at whose address no new one stands, is no longer given out. -/
theorem Own.GoesOn.not_given (goes : own.GoesOn h c (.system (.told may align))) (gone : p ∈ c.dealt.gone) (other : ∀ j, (p, j) ∉ c.dealt.new) (k : Nat) : ¬ own.given (c :: h) p k := by
  obtain ⟨_, _, ⟨bs, list, all⟩, _⟩ := goes
  intro g
  rcases (all.given p k).mp g with ⟨_, no⟩ | ⟨b, mem, at_, _⟩
  · exact no gone
  · exact other b.2.1 (list ▸ List.mem_map.mpr ⟨b, mem, by rw [at_]⟩)
/-- Every other block is still given out, with the same size. -/
theorem Own.GoesOn.still_given (goes : own.GoesOn h c (.system (.told may align))) (given : own.given h p k) (stays : p ∉ c.dealt.gone) : own.given (c :: h) p k := by
  obtain ⟨_, _, ⟨_, _, all⟩, _⟩ := goes
  exact (all.given p k).mpr (.inl ⟨given, stays⟩)
/-- A block that a later call may take back, and that is not gone, may still be taken back. -/
theorem Own.GoesOn.ours_still (goes : own.GoesOn h c (.system (.told may align))) (ours : own.Ours h p) (stays : p ∉ c.dealt.gone) : own.Ours (c :: h) p := by
  obtain ⟨m, given, inside⟩ := ours
  exact ⟨m, goes.still_given given stays, inside⟩
/-- A later call may take the new block back. `due`: what our function has shown at the call. -/
theorem Own.GoesOn.ours_new (goes : own.GoesOn h c (.system (.told may align))) (tidy : own.Tidy h) (within : own.Within h) (due : own.OwesBlock h c.first (.system (.told may align)))
    (one : c.dealt.new = [(p, n)]) : own.Ours (c :: h) p := by
  obtain ⟨_, m, new⟩ := goes.one_new one
  refine ⟨m, (new.given p m).mpr (.inr ⟨rfl, rfl⟩), fun q b => ?_⟩
  rcases new.outOf q b with free | ⟨x, mx, block⟩
  · exact within q free
  · obtain ⟨some, y, my, rfl⟩ := goes.2.1 x mx
    exact due.taken_whole tidy ⟨y, my, some, block⟩
/-- The new block shares no byte with any other block that is given out after the call. -/
theorem Own.GoesOn.new_apart (goes : own.GoesOn h c (.system (.told may align))) (tidy : own.Tidy h) (one : c.dealt.new = [(p, n)])
    {p' : BitVec 64} {j : Nat} (other : own.given (c :: h) p' j) (ne : p' ≠ p) (q : BitVec 64) (inside : Claim.bytes p n q) : ¬ Claim.bytes p' j q := by
  obtain ⟨_, m, new⟩ := goes.one_new one
  obtain ⟨i, lt, at_⟩ := inside
  exact (goes.tidy tidy).apart p m p' j ((new.given p m).mpr (.inr ⟨rfl, rfl⟩)) other ne.symm q ⟨i, Nat.lt_of_lt_of_le lt new.size.1, at_⟩

/-! ## The answer -/
/-- The one answer. `new` in the record are exactly its blocks, with their sizes, and the bytes that it names stand there; `gone` are the addresses that the model says are gone. -/
theorem Described.Deals.answer_back {d : Described} {value : d.Dealing} {base : BitVec 64} {E : Env} {m : Held d.blocks d.arrays d.vars d.errno d.coded}
    (fits : d.Deals value base own h c.first c.back c.dealt) (finds : d.Finds base own h E c.first m) :
    ∃ out, value (seen d.floats c.first) m out c.dealt.gone ∧ c.dealt.new = out.fresh.map (fun f => (f.at_, f.bytes.length)) ∧
      (∀ f ∈ out.fresh, ∀ (i : Nat) (b : BitVec 8), f.bytes[i]? = some (some b) → memory c.back (f.at_ + BitVec.ofNat 64 i) = some b) ∧
      d.answer.Holds c.first c.back.regs.gpr out.result (lengths d.arrays m.arrays) ∧ FloatResult.Holds c.back _ out.float ∧ out.left.Holds base own.errno c.first (memory c.back) m :=
  fits E m finds

/-! ## A function that takes nothing back -/
/-- It named no place where a block of ours may stand, so none is gone. -/
theorem Own.GoesOn.none_gone (goes : own.GoesOn h c (.system (.told [] align))) : c.dealt.gone = [] := by
  obtain ⟨_, places, _⟩ := goes
  refine List.eq_nil_iff_forall_not_mem.mpr fun p mp => ?_
  obtain ⟨_, x, mx, _⟩ := places p mp
  cases mx
/-- No new block: what is the library's and what is ours is as before. -/
theorem Own.GoesOn.no_block (goes : own.GoesOn h c (.system (.told [] align))) (none : c.dealt.new = []) : own.Same h (c :: h) := by
  have gone := goes.none_gone
  obtain ⟨bytes, given⟩ := goes.no_new none
  exact ⟨fun q => (bytes q).trans (by simp [gone]), fun p' j => (given p' j).trans (by simp [gone])⟩
/-- One new block of `n` bytes at `p`: it came out of the library's memory, and everything else is as before. The same words as after `malloc`. -/
theorem Own.GoesOn.one_block (goes : own.GoesOn h c (.system (.told [] align))) (one : c.dealt.new = [(p, n)]) :
    1 ≤ n ∧ ∃ m, own.New (c :: h) (own.bytes h) (own.given h) c.back p n m (.every align) := by
  have gone := goes.none_gone
  obtain ⟨pos, m, new⟩ := goes.one_new one
  refine ⟨pos, m, new.some, new.size, new.aligned, fun q b => ?_, new.notErrno, fun q => (new.bytes q).trans (by simp [gone]), fun p' j => (new.given p' j).trans (by simp [gone]), new.usable⟩
  simpa [gone] using new.outOf q b
/-- `answer_back`, where nothing can be gone. -/
theorem Described.Deals.answer {d : Described} {value : d.Dealing} {base : BitVec 64} {E : Env} {m : Held d.blocks d.arrays d.vars d.errno d.coded}
    (fits : d.Deals value base own h c.first c.back c.dealt) (goes : own.GoesOn h c (.system (.told [] align))) (finds : d.Finds base own h E c.first m) :
    ∃ out, value (seen d.floats c.first) m out [] ∧ c.dealt.new = out.fresh.map (fun f => (f.at_, f.bytes.length)) ∧
      (∀ f ∈ out.fresh, ∀ (i : Nat) (b : BitVec 8), f.bytes[i]? = some (some b) → memory c.back (f.at_ + BitVec.ofNat 64 i) = some b) ∧
      d.answer.Holds c.first c.back.regs.gpr out.result (lengths d.arrays m.arrays) ∧ FloatResult.Holds c.back _ out.float ∧ out.left.Holds base own.errno c.first (memory c.back) m := by
  obtain ⟨out, v, rest⟩ := fits.answer_back finds
  exact ⟨out, goes.none_gone ▸ v, rest⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
