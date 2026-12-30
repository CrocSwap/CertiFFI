/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeap
/-! Cases that must be refused and cases that must work under the heap definitions of JointClaim (START.md part E). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false


variable {H : Header} {own : Own} {E : Env} {s : State} {size : Nat}
  {all : List Area} {bs : List (BitVec 64 × Nat)} {h : History}

private theorem allocates_of_hit {c : Call} {a : Assumption}
    (hit : H.assumed[c.number]? = some a) (alloc : a.outside.allocates = true) :
    H.allocates = true := by
  unfold Header.allocates
  exact List.any_eq_true.mpr ⟨a, List.mem_of_getElem? hit, alloc⟩

private theorem takes_mem {r : Nat} {c : Call} {p : BitVec 64}
    (argEq : arg 64 c.first r = p) (ne : p ≠ 0#64) :
    p ∈ Outside.takesBack (.system (.takes r)) c.first c.back := by
  simp [Outside.takesBack, argEq, ne]

/-- Helper: any live block in `H.mine` freed by `c` leaves `scope` completely. -/
theorem after_free_not_in_scope {c : Call} {a : Assumption} {r n : Nat} {p q : BitVec 64}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (hit : H.assumed[c.number]? = some a)
    (kind : a.outside = .system (.takes r)) (argEq : arg 64 c.first r = p)
    (listed : (p, n) ∈ H.mine bs h) (inBlock : Claim.bytes p n q) :
    ¬ H.scope all bs (c :: h) q := by
  have acc := ok.mine heap st
  obtain ⟨m, le, _, g, _⟩ := acc.given (p, n) listed
  have ne : p ≠ 0#64 := ((ok.tidy heap.tidy).pos p m g).1
  have due : own.OwesBlock h c.first a.outside := by
    rw [kind]; exact .inr (argEq ▸ acc.ours listed)
  have took : p ∈ a.outside.takesBack c.first c.back := by
    rw [kind]; exact takes_mem argEq ne
  intro mem
  have hOut := scope_taken away heap st ok hit due took ⟨m, g, heap_prefix le inBlock⟩ mem
  rw [kind] at hOut
  obtain ⟨_, hm, _⟩ := hOut
  cases hm

/-- Case 1 (refused): a store into a handed block after `free` (its bytes are not in `scope`). -/
theorem handed_after_free {c : Call} {a : Assumption} {r n : Nat} {p q : BitVec 64}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (hit : H.assumed[c.number]? = some a)
    (kind : a.outside = .system (.takes r)) (argEq : arg 64 c.first r = p)
    (handed : (p, n) ∈ bs) (stillHere : p ∉ H.took h) (inBlock : Claim.bytes p n q) :
    ¬ H.scope all bs (c :: h) q := by
  have inStill : (p, n) ∈ H.still bs h := by
    rw [Header.still, List.mem_filter]
    exact ⟨handed, by simp [stillHere]⟩
  exact after_free_not_in_scope away heap st ok hit kind argEq
    (List.mem_append_right _ inStill) inBlock

/-- Case 2a (refused): a store into any block from our own allocations (`H.news`) after `free`. -/
theorem news_after_free {c : Call} {a : Assumption} {r n : Nat} {p q : BitVec 64}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (hit : H.assumed[c.number]? = some a)
    (kind : a.outside = .system (.takes r)) (argEq : arg 64 c.first r = p)
    (fresh : (p, n) ∈ H.news h) (inBlock : Claim.bytes p n q) :
    ¬ H.scope all bs (c :: h) q :=
  after_free_not_in_scope away heap st ok hit kind argEq
    (List.mem_append_left _ fresh) inBlock

/-- Case 2b (refused): a store into a block of our own `malloc` after `free`. -/
theorem malloc_after_free {c₁ c₂ : Call} {a₁ a₂ : Assumption} {z : Size} {al : Align} {r : Nat} {p q : BitVec 64}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own (c₁ :: h))
    (hit₁ : H.assumed[c₁.number]? = some a₁) (kind₁ : a₁.outside = .system (.gives z al))
    (got : arg 64 c₁.back 0 = p) (ne : p ≠ 0#64)
    (hit₂ : H.assumed[c₂.number]? = some a₂) (kind₂ : a₂.outside = .system (.takes r))
    (argEq : arg 64 c₂.first r = p)
    (inBlock : Claim.bytes p (z.of c₁.first) q) :
    ¬ H.scope all bs (c₂ :: c₁ :: h) q := by
  have fresh : (p, z.of c₁.first) ∈ H.news (c₁ :: h) := by
    simp [Header.news, hit₁, kind₁, Call.new, Call.gone, Outside.handsOut, got, ne]
  exact news_after_free away heap st ok hit₂ kind₂ argEq fresh inBlock

/-- Case 3 (refused): `free` twice fails `OwesBlock` at the second call. -/
theorem free_twice {c : Call} {v : State} {r r' : Nat} {p : BitVec 64}
    (go : own.GoesOn h c (.system (.takes r)))
    (arg₁ : arg 64 c.first r = p) (ne : p ≠ 0#64)
    (arg₂ : arg 64 v r' = p) :
    ¬ own.OwesBlock (c :: h) v (.system (.takes r')) := by
  intro due
  rw [Own.OwesBlock, arg₂] at due
  have now : own.Ours (c :: h) p := due.resolve_left ne
  have mem := go.taken (takes_mem arg₁ ne) now
  cases mem

/-- Case 4a (refused): `free` of the middle of a block fails `OwesBlock`. -/
theorem free_middle {v : State} {r : Nat} {p q : BitVec 64}
    (d : own.Tidy h) (inBlock : own.Block h p q) (neStart : q ≠ p) (neZero : q ≠ 0#64)
    (argEq : arg 64 v r = q) :
    ¬ own.OwesBlock h v (.system (.takes r)) := by
  intro due
  rw [Own.OwesBlock, argEq] at due
  exact d.middle inBlock neStart (due.resolve_left neZero)

/-- Case 4b (refused): `free` at an interior byte offset `0 < i < m` fails `OwesBlock`. -/
theorem free_middle_offset {v : State} {r m i : Nat} {p : BitVec 64}
    (d : own.Tidy h) (g : own.given h p m) (low : p.toNat + m ≤ 2^55)
    (pos : 0 < i) (lt : i < m) (argEq : arg 64 v r = p + BitVec.ofNat 64 i) :
    ¬ own.OwesBlock h v (.system (.takes r)) := by
  have pPos : p.toNat ≠ 0 := fun z => (d.pos p m g).1 (BitVec.eq_of_toNat_eq z)
  have neStart : p + BitVec.ofNat 64 i ≠ p := by
    intro eq
    have e := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  have neZero : p + BitVec.ofNat 64 i ≠ 0#64 := by
    intro eq
    have e := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  exact free_middle d ⟨m, g, i, lt, rfl⟩ neStart neZero argEq

/-- Case 5a (refused): a store one byte behind the `n` requested bytes when it still lies in the physical `m` bytes. -/
theorem one_past_in_padding {p : BitVec 64} {n m : Nat}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (listed : (p, n) ∈ H.mine bs h)
    (g : own.given h p m) (lt : n < m) :
    ¬ H.scope all bs h (p + BitVec.ofNat 64 n) :=
  scope_padding away heap st ok listed g (Nat.le_refl n) lt

/-- Case 5b (refused): a store one byte behind `n` when that byte belongs to the library (`own.bytes h`). -/
theorem one_past_in_library {p : BitVec 64} {n : Nat}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (inLib : own.bytes h (p + BitVec.ofNat 64 n)) :
    ¬ H.scope all bs h (p + BitVec.ofNat 64 n) :=
  fun mem => scope_away away heap st ok mem inLib

/-- Case 5c (refused): a store one byte behind `n` when it lies outside `all` and outside other live blocks. -/
theorem one_past_outside {p : BitVec 64} {n : Nat}
    (alloc : H.allocates = true) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (listed : (p, n) ∈ H.mine bs h)
    (notArea : ¬ InAreas all (p + BitVec.ofNat 64 n))
    (notOther : ∀ b ∈ H.mine bs h, b.1 ≠ p → ¬ Claim.bytes b.1 b.2 (p + BitVec.ofNat 64 n)) :
    ¬ H.scope all bs h (p + BitVec.ofNat 64 n) := by
  intro mem
  unfold Header.scope at mem
  rw [alloc] at mem
  rcases mem with ⟨inAll, _⟩ | ⟨b, mb, inB⟩
  · exact notArea inAll
  · by_cases eq : b.1 = p
    · have acc := ok.mine heap st
      have beq := block_unique acc.once mb listed eq
      subst beq
      obtain ⟨m, le, low, _, _⟩ := acc.given (p, n) listed
      obtain ⟨j, hj, e⟩ := inB
      have a := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at a
      omega
    · exact notOther b mb eq inB

/-- Case 6 (refused): `realloc(p, 0)` fails `OwesBlock`. -/
theorem realloc_zero {v : State} {r : Nat} {z : Size} {al : Align} (zero : z.of v = 0) :
    ¬ own.OwesBlock h v (.system (.moves r z al)) := by
  intro due
  exact due.1 zero

/-- Case 6 (concrete registers): `realloc(p, 0)` with size in `x1`. -/
theorem realloc_x1_zero {v : State} (zero : arg 64 v 1 = 0#64) :
    ¬ own.OwesBlock h v (.system (.moves 0 (.reg 1))) :=
  realloc_zero (by simp [Size.of, zero])

/-- Case 7 (refused): a store into the old block after a `realloc` that succeeded elsewhere. -/
theorem old_block_after_realloc_elsewhere {c : Call} {a : Assumption} {r : Nat} {z : Size} {al : Align}
    {p p' q : BitVec 64}
    (away : AwayOr own size s bs all) (heap : HeapGiven own E bs) (st : own.Starts bs)
    (ok : H.InOrder own h) (hit : H.assumed[c.number]? = some a)
    (kind : a.outside = .system (.moves r z al))
    (due : own.OwesBlock h c.first a.outside)
    (argOld : arg 64 c.first r = p) (neOld : p ≠ 0#64)
    (retNew : arg 64 c.back 0 = p') (neNew : p' ≠ 0#64)
    (old : own.Block h p q) (elsewhere : ¬ Claim.bytes p' (z.of c.first) q) :
    ¬ H.scope all bs (c :: h) q := by
  have took : p ∈ a.outside.takesBack c.first c.back := by
    rw [kind]; simp [Outside.takesBack, argOld, retNew, neOld, neNew]
  intro mem
  have hOut := scope_taken away heap st ok hit due took old mem
  rw [kind] at hOut
  simp [Call.new, Call.gone, Outside.handsOut, retNew, neNew, InBlocks] at hOut
  exact elsewhere hOut

/-- Case 7b (refused): after `realloc` moves `p` to a different address `p' ≠ p`, `p` is no longer `Ours`. -/
theorem old_ptr_not_ours_after_realloc {c : Call} {r : Nat} {z : Size} {al : Align} {p p' : BitVec 64}
    (go : own.GoesOn h c (.system (.moves r z al)))
    (argOld : arg 64 c.first r = p) (neOld : p ≠ 0#64)
    (retNew : arg 64 c.back 0 = p') (neNew : p' ≠ 0#64) (moved : p' ≠ p) :
    ¬ own.Ours (c :: h) p := by
  intro now
  have took : p ∈ Outside.takesBack (.system (.moves r z al)) c.first c.back := by
    simp [Outside.takesBack, argOld, retNew, neOld, neNew]
  have mem := go.taken took now
  simp [Call.new, Call.gone, Outside.handsOut, retNew, neNew] at mem
  exact moved mem.symm

/-- Case 8a (refused): a live new block that `fresh` does not name makes `Tells` false. -/
theorem unnamed_fresh_fails_tells {t : State} {V : Bytes} {fresh : List Fresh}
    {gone : List (BitVec 64)} {p : BitVec 64} {n : Nat}
    (alloc : H.allocates = true) (live : (p, n) ∈ H.news h)
    (omitted : ∀ f ∈ fresh, f.at_ ≠ p) :
    ¬ H.Tells bs h t V fresh gone := by
  intro tells
  unfold Header.Tells at tells
  rw [alloc] at tells
  have mem := tells.1.mem_iff.mpr live
  obtain ⟨f, mf, eq⟩ := List.mem_map.mp mem
  exact omitted f mf (congrArg Prod.fst eq)

/-- Case 8b (refused): after a `malloc` that returned `p ≠ 0`, omitting `p` from `fresh` makes `Tells` false. -/
theorem unnamed_malloc_fails_tells {c : Call} {a : Assumption} {z : Size} {al : Align}
    {t : State} {V : Bytes} {fresh : List Fresh} {gone : List (BitVec 64)} {p : BitVec 64}
    (hit : H.assumed[c.number]? = some a) (kind : a.outside = .system (.gives z al))
    (got : arg 64 c.back 0 = p) (ne : p ≠ 0#64)
    (omitted : ∀ f ∈ fresh, f.at_ ≠ p) :
    ¬ H.Tells bs (c :: h) t V fresh gone := by
  have alloc : H.allocates = true := allocates_of_hit hit (by rw [kind]; rfl)
  have live : (p, z.of c.first) ∈ H.news (c :: h) := by
    simp [Header.news, hit, kind, Call.new, Call.gone, Outside.handsOut, got, ne]
  exact unnamed_fresh_fails_tells alloc live omitted

/-- Case 10a (refused: "malloc never gives NULL"): NULL with unchanged heap always satisfies `GoesOn`. -/
theorem malloc_null_goesOn {c : Call} {z : Size} {al : Align}
    (retZero : arg 64 c.back 0 = 0#64) (same : own.Same h (c :: h)) :
    own.GoesOn h c (.system (.gives z al)) :=
  .inl ⟨retZero, same⟩

/-- Case 11 (allowed): after a failed `realloc`, the old block remains in `scope`, retains `StoreAccess`
and `NormalLeaf`, and keeps its byte contents. -/
theorem failed_realloc_keeps_block {c : Call} {a : Assumption} {r n i : Nat} {z : Size} {al : Align}
    {p : BitVec 64}
    (heap : HeapGiven own E bs) (st : own.Starts bs) (ok : H.InOrder own h)
    (hit : H.assumed[c.number]? = some a) (kind : a.outside = .system (.moves r z al))
    (argOld : arg 64 c.first r = p) (failed : arg 64 c.back 0 = 0#64)
    (go : own.GoesOn h c a.outside)
    (listed : (p, n) ∈ H.mine bs h) (hi : i < n)
    (acc : StoreAccess c.first (p + BitVec.ofNat 64 i) 1) :
    H.scope all bs (c :: h) (p + BitVec.ofNat 64 i) ∧
    StoreAccess c.back (p + BitVec.ofNat 64 i) 1 ∧
    ((memory c.first (p + BitVec.ofNat 64 i)).isSome = true → memory c.back (p + BitVec.ofNat 64 i) = memory c.first (p + BitVec.ofNat 64 i)) ∧
    (IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset c.first) (p + BitVec.ofNat 64 i) →
     IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset c.back) (p + BitVec.ofNat 64 i)) := by
  have alloc : H.allocates = true := allocates_of_hit hit (by rw [kind]; rfl)
  have inMine : (p, n) ∈ H.mine bs (c :: h) := by
    rw [Header.mine_cons hit, kind]
    simp [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, failed, listed]
  have inScope : H.scope all bs (c :: h) (p + BitVec.ofNat 64 i) := by
    unfold Header.scope
    rw [alloc]
    exact .inr ⟨(p, n), inMine, i, hi, rfl⟩
  rw [kind] at go
  rcases go with ⟨_, _, stays, sameMem⟩ | ⟨⟨_, f⟩, _⟩
  · obtain ⟨m, le, _, g, _⟩ := (ok.mine heap st).given (p, n) listed
    have inOld : own.Block h (arg 64 c.first r) (p + BitVec.ofNat 64 i) := by
      rw [argOld]; exact ⟨m, g, i, Nat.lt_of_lt_of_le hi le, rfl⟩
    have free_ : ¬ own.bytes h (p + BitVec.ofNat 64 i) := (ok.tidy heap.tidy).out p m g _ ⟨i, Nat.lt_of_lt_of_le hi le, rfl⟩
    refine ⟨inScope, ?_, sameMem _ inOld, fun norm => stays.normal _ (.inl free_) norm⟩
    apply stays.write (p + BitVec.ofNat 64 i) 1 _ acc
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [BitVec.add_zero]; exact .inl free_
  · exact absurd failed f.some

/-- Case 12a (allowed): with `Tidy h`, `realloc(NULL, n)` (for `n ≠ 0`) satisfies `OwesBlock`, takes no
bytes, has an empty old block at 0, and its `GoesOn` is that of `malloc(n)`. After NULL `.moves` also says here what can still be used; for `malloc` the same sentence stands in `BackSystem.stays`. -/
theorem realloc_null_as_malloc {c : Call} {r : Nat} {z : Size} {al : Align}
    (d : own.Tidy h) (isNull : arg 64 c.first r = 0#64) (nz : z.of c.first ≠ 0) :
    own.OwesBlock h c.first (.system (.moves r z al)) ∧
    (∀ q, ¬ own.Taken h c.first (.system (.moves r z al)) q) ∧
    (∀ q, ¬ own.Block h 0#64 q) ∧
    (own.GoesOn h c (.system (.moves r z al)) ↔ own.GoesOn h c (.system (.gives z al)) ∧
      (arg 64 c.back 0 = 0 → StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) c.first c.back)) := by
  have noZero : ∀ m, ¬ own.given h 0#64 m := fun m g => (d.pos 0#64 m g).1 rfl
  have noBlock : ∀ q, ¬ own.Block h 0#64 q := fun q ⟨m, g, _⟩ => noZero m g
  refine ⟨⟨nz, .inl isNull⟩, fun q hT => hT.1 isNull, noBlock, ?_⟩
  simp only [Own.GoesOn, isNull]
  constructor
  · rintro (⟨zero, same, stays, _⟩ | ⟨⟨m, f⟩, _⟩)
    · exact ⟨.inl ⟨zero, same⟩, fun _ => stays⟩
    · refine ⟨.inr ⟨m, ⟨f.some, f.size, f.aligned, ?_, f.notErrno, ?_, ?_, f.usable⟩⟩, fun zero => absurd zero f.some⟩
      · intro q b; exact (f.outOf q b).resolve_right (noBlock q)
      · intro q; rw [f.bytes q]; exact ⟨fun ⟨hL, hB⟩ => ⟨hL.resolve_right (noBlock q), hB⟩, fun ⟨hL, hB⟩ => ⟨.inl hL, hB⟩⟩
      · intro p' k; rw [f.given p' k]
        exact ⟨fun hG => hG.elim (fun x => .inl x.1) .inr, fun hG => hG.elim (fun g => .inl ⟨g, (d.pos p' k g).1⟩) .inr⟩
  · rintro ⟨⟨zero, same⟩ | ⟨m, f⟩, stays⟩
    · exact .inl ⟨zero, same, stays zero, fun q b => absurd b (noBlock q)⟩
    · refine .inr ⟨⟨m, ⟨f.some, f.size, f.aligned, ?_, f.notErrno, ?_, ?_, f.usable⟩⟩, fun k g => absurd g (noZero k)⟩
      · intro q b; exact .inl (f.outOf q b)
      · intro q; rw [f.bytes q]; exact ⟨fun ⟨hL, hB⟩ => ⟨.inl hL, hB⟩, fun ⟨hL, hB⟩ => ⟨hL.resolve_right (noBlock q), hB⟩⟩
      · intro p' k; rw [f.given p' k]
        exact ⟨fun hG => hG.elim (fun g => .inl ⟨g, (d.pos p' k g).1⟩) .inr, fun hG => hG.elim (fun x => .inl x.1) .inr⟩

/-- Case 13a (allowed): after `free(p)` (`p ≠ 0`), all bytes of `p`'s old block are back in `own.bytes` and
`p` is no longer in `own.given`. -/
theorem reuse_after_free_ready {c : Call} {r : Nat} {p : BitVec 64}
    (go : own.GoesOn h c (.system (.takes r)))
    (argEq : arg 64 c.first r = p) (ne : p ≠ 0#64) :
    (∀ q, own.Block h p q → own.bytes (c :: h) q) ∧ (∀ m, ¬ own.given (c :: h) p m) := by
  have h2 := go.2 (argEq ▸ ne)
  rw [argEq] at h2
  exact ⟨fun q b => (h2.1 q).mpr (.inr b), fun m g => ((h2.2 p m).mp g).2 rfl⟩


/-! Concrete witnesses using `FourBlocks` (cases 9, 10, 12, 13). -/

open FourBlocks

/-- Case 9 (refused: "the bytes of a new block are zero"): some allowed `malloc` return yields a non-zero
byte (`0xA5 ≠ 0`) at the start of the new block. -/
theorem malloc_not_zero :
    ∃ (u : Own) (E : Env) (c : Call), u.Starts [] ∧ HeapGiven u E [] ∧
      arg 64 c.first 0 = 1 ∧ arg 64 c.back 0 = 4096 ∧
      Returns (.system (.gives (.reg 0))) E c.first c.back c.dealt u [] ∧
      Kept (.system (.gives (.reg 0))) false .last (Known.contract u [] .malloc) E 0 c.first c.back u [] ∧
      u.GoesOn [] c (.system (.gives (.reg 0))) ∧ u.Tidy [c] ∧
      u.New [c] (u.bytes []) (u.given []) c.back (arg 64 c.back 0) 1 64 ∧
      memory c.back (arg 64 c.back 0) ≠ some 0#8 := by
  have one := give (h := []) first_available
  refine ⟨library, machine, alloc, Heap.starts, reach, rfl, rfl, returns [] 4096, kept [] 4096,
    one, one.tidy initial, give_new initial one, ?_⟩
  have b := read_byte.bytes 0 (by decide)
  rw [BitVec.add_zero] at b
  change memory (state 4096) 4096 ≠ some 0#8
  rw [b]
  decide

/-- Case 10b (refused: "malloc never gives NULL"): NULL is an allowed return for `malloc`. -/
theorem malloc_can_give_null :
    ∃ (u : Own) (E : Env) (c : Call), u.Starts [] ∧ HeapGiven u E [] ∧
      arg 64 c.first 0 = 1 ∧ arg 64 c.back 0 = 0#64 ∧
      Returns (.system (.gives (.reg 0))) E c.first c.back c.dealt u [] ∧
      Kept (.system (.gives (.reg 0))) false .last (Known.contract u [] .malloc) E 0 c.first c.back u [] ∧
      u.GoesOn [] c (.system (.gives (.reg 0))) ∧ u.Tidy [c] :=
  ⟨library, machine, fail, Heap.starts, reach, rfl, rfl, returns [] 0, kept [] 0,
    null [], (null []).tidy initial⟩

/- Case 12b (allowed): a concrete `realloc(NULL, 1)` call succeeds and gives a new block at 4096. -/
namespace ReallocNull
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.Entry.CallSafety
open IsaWitness.Release.Export IsaWitness.Std.Translate IsaWitness.Std.UserView
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 20000

abbrev entryInput : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0).setIfInBounds 1 1, 4368, false, 0#2⟩
abbrev entryState : State := @Platform.Linked.state entryInput mapping 0
def op (_ : Nat) : Outside := .system (.moves 0 (.reg 1))
def lib : Own := pool.owner (fun _ => 64) op 4352 [] (fun _ _ _ _ => True)
def call : Call := ⟨0, entryState, state 4096, .none⟩

theorem same_cfg (q : BitVec 64) :
    cfgAt (seeReset (state 4096)) q = cfgAt (seeReset entryState) q := by
  apply S3RebuildCfg.cfgAt_of_agree
  intro l hl
  have ok : S3RebuildCfg.rebuildLocs.all ReturnState.unchanged = true := by decide
  have yes := List.all_eq_true.mp ok l hl
  refine Eq.trans ?_ (LocAlg.copy_self l (seeReset (state 4096)).regs)
  unfold ReturnState.unchanged at yes
  split at yes <;> first | rfl | contradiction

theorem goes : lib.GoesOn [] call (op 0) := by
  apply Heap.goesOn (kind := op) (c := call)
  change if arg 64 (state 4096) 0 = 0 then _ else
    (pool.put (arg 64 entryState 0)).Fits 4352 (state 4096) (Size.of entryState (.reg 1)) 64 ∧
    ∀ j, pool.given (arg 64 entryState 0) j → ∀ i < min j (Size.of entryState (.reg 1)), (memory entryState (arg 64 entryState 0 + BitVec.ofNat 64 i)).isSome = true →
      memory (state 4096) (arg 64 (state 4096) 0 + BitVec.ofNat 64 i) =
      memory entryState (arg 64 entryState 0 + BitVec.ofNat 64 i)
  rw [ite_eq_right (by decide +kernel)]
  refine ⟨?_, fun _ g => False.elim g⟩
  rw [show Size.of entryState (.reg 1) = 1 by decide +kernel]
  exact fits (fun q b => .inl (first_available q b))

theorem kept_ : Kept (op 0) false .last (Known.contract lib [] .realloc) machine 0
    entryState (state 4096) lib [] := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_, ?_, trivial⟩
  · intro q _ normal
    simp only [ReadReadyView.NormalLeaf, same_cfg]
    exact normal
  · intro b n _ store
    refine ⟨?_, ?_, store.low⟩
    · simp only [IsaWitness.Release.Export.KitMem.WriteNoAlias, el0ReadPA?, same_cfg]
      exact store.alias
    · simp only [el0Write?, same_cfg]
      exact store.wr
  · intro j hj high _
    have ne0 : j ≠ 0 := by omega
    have ne1 : j ≠ 1 := by omega
    change ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 4096)[j] =
      (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0).setIfInBounds 1 1)[j]
    simp [Ne.symm ne0, Ne.symm ne1]
  · exact fun _ _ _ => rfl
  · intro q _ _ _ _
    simp only [memory, el0ReadByte?, same_cfg]
    rfl

end ReallocNull

theorem realloc_null_can_give :
    ∃ (u : Own) (E : Env) (c : Call), u.Starts [] ∧ HeapGiven u E [] ∧
      arg 64 c.first 0 = 0#64 ∧ arg 64 c.first 1 = 1#64 ∧ arg 64 c.back 0 = 4096#64 ∧
      u.OwesBlock [] c.first (.system (.moves 0 (.reg 1))) ∧
      Returns (.system (.moves 0 (.reg 1))) E c.first c.back c.dealt u [] ∧
      Kept (.system (.moves 0 (.reg 1))) false .last (Known.contract u [] .realloc) E 0 c.first c.back u [] ∧
      u.GoesOn [] c (.system (.moves 0 (.reg 1))) ∧ u.Tidy [c] ∧
      u.New [c] (u.bytes []) (u.given []) c.back (arg 64 c.back 0) 1 64 := by
  have init : ReallocNull.lib.Tidy [] :=
    ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h,
     fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
  have hr : HeapGiven ReallocNull.lib machine [] := by
    refine ⟨init, nofun, .nil, ?_⟩
    exact reach.reach
  have go := ReallocNull.goes
  have harg0 : arg 64 ReallocNull.call.first 0 = 0#64 := by decide +kernel
  have harg1 : arg 64 ReallocNull.call.first 1 = 1#64 := by decide +kernel
  have hret : arg 64 ReallocNull.call.back 0 = 4096#64 := by decide +kernel
  have hsz : Size.of ReallocNull.call.first (.reg 1) = 1 := by decide +kernel
  have asMalloc := ((realloc_null_as_malloc init (c := ReallocNull.call) (r := 0) (z := .reg 1) harg0 (by rw [hsz]; decide)).2.2.2.mp go).1
  rcases asMalloc with ⟨zero, _⟩ | ⟨m, f⟩
  · exact absurd (hret ▸ zero) (by decide)
  · have sizeEq : ReallocNull.lib.given [ReallocNull.call] 4096#64 64 := by
      change (pool.after (fun _ => 64) ReallocNull.op [ReallocNull.call]).given 4096#64 64
      rw [Heap.after, show ReallocNull.op ReallocNull.call.number = .system (.moves 0 (.reg 1)) from rfl,
        Heap.next, ite_eq_right (by rw [hret]; decide : arg 64 ReallocNull.call.back 0 ≠ 0)]
      exact .inr ⟨hret.symm, rfl, by decide⟩
    have assigned := (f.given 4096#64 m).mpr (.inr ⟨hret.symm, rfl⟩)
    have eq := (f.tidy init).one _ _ _ assigned sizeEq
    subst m
    rw [hsz] at f
    exact ⟨ReallocNull.lib, machine, ReallocNull.call, Heap.starts, hr,
      harg0, harg1, hret, ⟨by rw [hsz]; decide, .inl harg0⟩,
      ⟨⟨rfl, rfl⟩, trivial, rfl⟩, ReallocNull.kept_, go, go.tidy init, f⟩

/-- Case 13b (allowed): concrete witness that the same address (4096) can be given out again after `free`. -/
theorem reuse_after_free :
    library.GoesOn [] alloc (operation 0) ∧
    library.GoesOn [alloc] fail (operation 0) ∧ arg 64 fail.back 0 = 0 ∧
    library.OwesBlock [fail, alloc] release.first (operation 1) ∧
    library.GoesOn [fail, alloc] release (operation 1) ∧
    ¬ library.Ours [release, fail, alloc] 4096 ∧
    library.GoesOn [release, fail, alloc] alloc (operation 0) ∧
    library.New [alloc, release, fail, alloc] (library.bytes [release, fail, alloc])
      (library.given [release, fail, alloc]) (state 4096) 4096 1 64 ∧
    library.Tidy [alloc, release, fail, alloc] :=
  FourBlocks.again


end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
