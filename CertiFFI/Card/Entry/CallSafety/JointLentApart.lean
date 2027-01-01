/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeap
import CertiFFI.Card.Entry.CallSafety.JointLentRules
/-! # Lent memory beside an allocator
A function asks for memory with one call, and a later call hands out a new block or takes one back. Does that block ever meet what was lent? No: `LentWell.stays_apart`.
`own.whole` is all memory that the library had at the start and the blocks that the caller handed over. It never changes. Each byte of it is at every moment the library's, or it lies in a block that is ours (`InOrder.covered`).
What is lent lies in neither when the lending call comes back, so it lies outside `own.whole` (`LentWell.foreign`). And every block that is ever handed out lies inside. -/
noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
variable {H : Header} {own other : Own} {E : Env} {h k : History} {c : Call} {o : Outside} {t : State} {bs cs : List (BitVec 64 × Nat)}

/-- Each byte of `own.whole` is the library's after the calls `h`, or lies in one of the blocks `bs`. -/
def Own.Covered (own : Own) (h : History) (bs : List (BitVec 64 × Nat)) : Prop := ∀ q, own.whole q → own.bytes h q ∨ ∃ b ∈ bs, own.Block h b.1 q

theorem Own.Covered.same (l : own.Covered h bs) (s : own.Same h k) : own.Covered k bs := fun q w =>
  (l q w).imp (s.1 q).mpr fun ⟨b, mem, m, g, x⟩ => ⟨b, mem, m, (s.2 _ _).mpr g, x⟩

theorem Own.Covered.more (l : own.Covered h bs) (sub : ∀ b ∈ bs, b ∈ cs) : own.Covered h cs := fun q w =>
  (l q w).imp id fun ⟨b, mem, x⟩ => ⟨b, sub b mem, x⟩

theorem Own.Covered.removeAll (l : own.Covered h bs) (ps : List (BitVec 64)) : (own.reclaimAll ps).Covered h (bs.filter fun b => !ps.contains b.1) := by
  intro q w
  rcases l q w with lib | ⟨b, mem, m, g, x⟩
  · exact .inl (.inl lib)
  · by_cases gone : b.1 ∈ ps
    · exact .inl (.inr ⟨b.1, gone, m, g, x⟩)
    · exact .inr ⟨b, List.mem_filter.mpr ⟨mem, by simpa using gone⟩, m, ⟨g, gone⟩, x⟩

theorem Own.Covered.remove (l : own.Covered h bs) (p : BitVec 64) : (own.reclaim p).Covered h (bs.filter fun b => ![p].contains b.1) := by
  intro q w
  rcases l q w with lib | ⟨b, mem, m, g, x⟩
  · exact .inl (.inl lib)
  · by_cases gone : b.1 = p
    · exact .inl (.inr (gone ▸ ⟨m, g, x⟩))
    · exact .inr ⟨b, List.mem_filter.mpr ⟨mem, by simpa using gone⟩, m, ⟨g, gone⟩, x⟩

theorem Own.New.covered {p : BitVec 64} {n m : Nat} {al : Align} (f : other.New k (own.bytes h) (own.given h) t p n m al) (l : own.Covered h bs) (eq : other.whole = own.whole) : other.Covered k ((p, n) :: bs) := by
  intro q w
  rcases l q (eq ▸ w) with lib | ⟨b, mem, j, g, x⟩
  · by_cases new : Claim.bytes p m q
    · exact .inr ⟨(p, n), List.mem_cons_self, m, (f.given _ _).mpr (.inr ⟨rfl, rfl⟩), new⟩
    · exact .inl ((f.bytes q).mpr ⟨lib, new⟩)
  · exact .inr ⟨b, List.mem_cons_of_mem _ mem, j, (f.given _ _).mpr (.inl g), x⟩

theorem Own.NewAll.covered {align : Nat} {fresh : List (BitVec 64 × Nat × Nat)} (f : other.NewAll k (own.bytes h) (own.given h) t align fresh) (l : own.Covered h bs) (eq : other.whole = own.whole) :
    other.Covered k (fresh.map (fun b => (b.1, b.2.1)) ++ bs) := by
  intro q w
  rcases l q (eq ▸ w) with lib | ⟨b, mem, j, g, x⟩
  · by_cases new : ∃ b ∈ fresh, Claim.bytes b.1 b.2.2 q
    · obtain ⟨b, mem, x⟩ := new
      exact .inr ⟨(b.1, b.2.1), List.mem_append_left _ (List.mem_map.mpr ⟨b, mem, rfl⟩), b.2.2, (f.given _ _).mpr (.inr ⟨b, mem, rfl, rfl⟩), x⟩
    · exact .inl ((f.bytes q).mpr ⟨lib, new⟩)
  · exact .inr ⟨b, List.mem_append_right _ mem, j, (f.given _ _).mpr (.inl g), x⟩

/-- One call: no byte gets lost. -/
theorem Own.GoesOn.covered (go : own.GoesOn h c o) (l : own.Covered h bs) : own.Covered (c :: h) (c.new o ++ bs.filter (fun b => !(c.gone o).contains b.1)) := by
  cases o with
  | quiet => simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack] using l.same go
  | system b =>
    cases b with
    | none => simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack] using l.same go
    | gives z =>
      rcases go with ⟨e, s⟩ | ⟨_, f⟩
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same s
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, f.some] using f.covered l rfl
    | takes r =>
      by_cases e : arg 64 c.first r = 0
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same (go.1 e)
      · simp only [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, ite_eq_right e, List.nil_append]
        exact fun q w => (l.remove _ q w).imp ((go.2 e).1 q).mpr fun ⟨b, mem, m, g, x⟩ => ⟨b, mem, m, ((go.2 e).2 _ _).mpr g, x⟩
    | moves r z =>
      rcases go with ⟨e, s, _⟩ | ⟨⟨_, f⟩, _⟩
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same s
      · have add := Own.New.covered (own := own.reclaim (arg 64 c.first r)) f (l.remove _) rfl
        have nz : arg 64 c.back 0 ≠ 0 := f.some
        by_cases zero : arg 64 c.first r = 0
        · refine add.more fun b mem => ?_
          simp only [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, ite_eq_right nz, zero, or_true, ite_true, List.singleton_append]
          rcases List.mem_cons.mp mem with rfl | mem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (by simpa using (List.mem_filter.mp mem).1)
        · simp only [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, ite_eq_right nz, ite_eq_right (not_or_intro nz zero), List.singleton_append]
          exact add
    | told may align =>
      obtain ⟨_, _, ⟨_, eq, f⟩, _⟩ := go
      have add := Own.NewAll.covered (own := own.reclaimAll c.dealt.gone) f (l.removeAll _) rfl
      rw [eq] at add; exact add

/-- Every byte of `own.whole` is the library's, or lies in a block that is ours. -/
theorem Header.InOrder.covered (ok : H.InOrder own h) (st : own.Starts bs) : own.Covered h (H.mine bs h) := by
  induction h with
  | nil =>
    have all_ : H.mine bs [] = bs := by simp [filter_all_blocks, Header.mine, Header.news, Header.still, Header.took]
    rw [all_]; exact fun q w => (st.iff q).mp w
  | cons c h ih =>
    obtain ⟨prev, a, hit, _, go⟩ := ok
    rw [Header.mine_cons hit]; exact go.covered (ih prev)

/-- What is lent lies outside all memory that the library had at the start, and outside the caller's blocks. -/
theorem LentWell.foreign {all : List Area} {b : BitVec 64 × Nat × Nat} (w : LentWell own h (H.writes own all bs h) t b) (ok : H.InOrder own h) (st : own.Starts bs) {q : BitVec 64} (inside : Claim.bytes b.1 b.2.1 q) : ¬ own.whole q := fun all_ =>
  (ok.covered st q all_).elim (w.apart q inside).1 fun mine => (w.apart q inside).2 (.inr mine)

/-- And so it stays: after any calls `k`, also later ones that hand out blocks, no byte of it is the library's, and our function may write none of it. -/
theorem LentWell.stays_apart {all : List Area} {b : BitVec 64 × Nat × Nat} (w : LentWell own h (H.writes own all bs h) t b) (ok : H.InOrder own h) (st : own.Starts bs) (heap : HeapGiven own E bs) (later : H.InOrder own k)
    {q : BitVec 64} (inside : Claim.bytes b.1 b.2.1 q) : ¬ own.bytes k q ∧ ¬ H.writes own all bs k q := by
  have out := w.foreign ok st inside
  refine ⟨fun lib => out (later.within heap.tidy st q lib), ?_⟩
  rintro (area | ⟨b', mem, m, g, x⟩)
  · exact (w.apart q inside).2 (.inl area)
  · obtain ⟨j, _, _, g', whole⟩ := (later.mine heap st).given b' mem
    exact out (whole q ((later.tidy heap.tidy).one _ _ _ g g' ▸ x))
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
