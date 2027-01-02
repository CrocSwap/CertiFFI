/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimNeverState
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! What the history of the calls says about the heap (version 8, part a). Lemmas only, no definition of the claim.
Kept along every chain of calls: `Own.Tidy` (`GoesOn.tidy`), the library's bytes inside `whole` (`GoesOn.within`), and `Header.mine`: each block it lists is given out, lies in `whole`, and no two begin at one address (`InOrder.mine`).
Our own steps: `scope_away` (never the library's memory), `scope_taken` (after a realloc not the old block, unless its bytes were given out again), `scope_padding` (not the bytes past the size asked for).
Joining: `Own.shift` is the library as a called function finds it after the calls `h₀`; `ExtendsPlan` carries a run over to a larger plan.
`malloc_can_give`: the premises about malloc can be met, with a block that is not NULL. It does not say that a real malloc behaves so. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {own other : Own} {h k : History} {c : Call} {o : Outside}
  {p q : BitVec 64} {m n : Nat} {t : State} {bs : List (BitVec 64 × Nat)}

theorem heap_first (p : BitVec 64) (pos : 1 ≤ m) : Claim.bytes p m p :=
  ⟨0, pos, by simp⟩

theorem heap_prefix (le : n ≤ m) (mem : Claim.bytes p n q) : Claim.bytes p m q := by
  obtain ⟨i, hi, e⟩ := mem
  exact ⟨i, Nat.lt_of_lt_of_le hi le, e⟩

theorem Own.Tidy.congr (d : own.Tidy h)
    (l : ∀ q, other.bytes k q ↔ own.bytes h q)
    (g : ∀ p m, other.given k p m ↔ own.given h p m) : other.Tidy k where
  pos p m b := d.pos p m ((g p m).mp b)
  one p m j b e := d.one p m j ((g p m).mp b) ((g p j).mp e)
  out p m b q x a := d.out p m ((g p m).mp b) q x ((l q).mp a)
  apart p m r j b e := d.apart p m r j ((g p m).mp b) ((g r j).mp e)

theorem Own.Tidy.same (d : own.Tidy h) (s : own.Same h k) : own.Tidy k :=
  d.congr s.1 s.2

/-- The intermediate heap in a move, before the new allocation. -/
def Own.reclaim (own : Own) (p : BitVec 64) : Own :=
  { own with bytes := fun h q => own.bytes h q ∨ own.Block h p q
             given := fun h r m => own.given h r m ∧ r ≠ p }

theorem Own.Tidy.back (d : own.Tidy h) (p : BitVec 64) : (own.reclaim p).Tidy h where
  pos a j x := d.pos a j x.1
  one a i j x y := d.one a i j x.1 y.1
  out a i x r b := by
    rintro (l | ⟨j, g, e⟩)
    · exact d.out a i x.1 r b l
    · exact d.apart a i p j x.1 g x.2 r b e
  apart a i r j x y := d.apart a i r j x.1 y.1

variable {al : Align}

theorem Own.New.unused (f : other.New k (own.bytes h) (own.given h) t p n m al)
    (d : own.Tidy h) (j : Nat) : ¬ own.given h p j :=
  fun g => d.out p j g p (heap_first p (d.pos p j g).2) (f.outOf p (heap_first p f.size.2.1))

theorem Own.New.tidy (f : other.New k (own.bytes h) (own.given h) t p n m al)
    (d : own.Tidy h) : other.Tidy k := by
  have new := f.unused d
  constructor
  · intro a j g
    rcases (f.given a j).mp g with x | ⟨rfl, rfl⟩
    · exact d.pos a j x
    · exact ⟨f.some, f.size.2.1⟩
  · intro a i j b e
    rcases (f.given a i).mp b with x | ⟨rfl, rfl⟩ <;>
      rcases (f.given _ j).mp e with y | ⟨eq, rfl⟩
    · exact d.one a i j x y
    · exact absurd (eq ▸ x) (new i)
    · exact absurd y (new j)
    · rfl
  · intro a i b r x l
    rcases (f.given a i).mp b with g | ⟨rfl, rfl⟩
    · exact d.out a i g r x ((f.bytes r).mp l).1
    · exact ((f.bytes r).mp l).2 x
  · intro a i r j b e ne u x y
    rcases (f.given a i).mp b with g | ⟨rfl, rfl⟩ <;>
      rcases (f.given r j).mp e with l | ⟨rfl, rfl⟩
    · exact d.apart a i r j g l ne u x y
    · exact d.out a i g u x (f.outOf u y)
    · exact d.out r j l u y (f.outOf u x)
    · exact ne rfl

def Own.reclaimAll (own : Own) (ps : List (BitVec 64)) : Own :=
  { own with bytes := fun h q => own.bytes h q ∨ ∃ p ∈ ps, own.Block h p q
             given := fun h r m => own.given h r m ∧ r ∉ ps }

theorem Own.Tidy.backAll (d : own.Tidy h) (ps : List (BitVec 64)) :
    (own.reclaimAll ps).Tidy h where
  pos a j x := d.pos a j x.1
  one a i j x y := d.one a i j x.1 y.1
  out a i x r b := by
    rintro (l | ⟨p,mp,j,g,e⟩)
    · exact d.out a i x.1 r b l
    · exact d.apart a i p j x.1 g (fun eq => x.2 (eq.symm ▸ mp)) r b e
  apart a i r j x y := d.apart a i r j x.1 y.1

variable {fresh : List (BitVec 64 × Nat × Nat)} {align : Nat}

theorem Own.NewAll.first (f : other.NewAll k (own.bytes h) (own.given h) t align fresh)
    {b} (mb : b ∈ fresh) : Claim.bytes b.1 b.2.2 b.1 :=
  heap_first _ (Nat.le_trans (f.each b mb).2.1 (f.each b mb).2.2.1)

theorem Own.NewAll.unused (f : other.NewAll k (own.bytes h) (own.given h) t align fresh)
    (d : own.Tidy h) {b} (mb : b ∈ fresh) (j : Nat) : ¬ own.given h b.1 j :=
  fun g => d.out _ _ g _ (heap_first _ (d.pos _ _ g).2)
    ((f.each b mb).2.2.2.2.2.1 _ (f.first mb)).1

theorem Own.NewAll.tidy (f : other.NewAll k (own.bytes h) (own.given h) t align fresh)
    (d : own.Tidy h) : other.Tidy k := by
  let R := fun (a b : BitVec 64 × Nat × Nat) =>
    a = b ∨ ∀ q, Claim.bytes a.1 a.2.2 q → ¬ Claim.bytes b.1 b.2.2 q
  have pair : ∀ ⦃a⦄, a ∈ fresh → ∀ ⦃b⦄, b ∈ fresh → R a b :=
    List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ => .inl rfl)
      (f.apart.imp fun r => .inr r) (f.apart.imp fun r => .inr fun q x y => r q y x)
  constructor
  · intro a j g
    rcases (f.given a j).mp g with x | ⟨b,mb,rfl,rfl⟩
    · exact d.pos a j x
    · exact ⟨(f.each _ mb).1,Nat.le_trans (f.each _ mb).2.1 (f.each _ mb).2.2.1⟩
  · intro a i j b e
    rcases (f.given a i).mp b with x | ⟨u,mu,rfl,rfl⟩ <;>
      rcases (f.given _ j).mp e with y | ⟨v,mv,eq,rfl⟩
    · exact d.one _ _ _ x y
    · exact f.unused d mv _ (eq.symm ▸ x) |>.elim
    · exact f.unused d mu _ y |>.elim
    · rcases pair mu mv with rfl | sep
      · rfl
      · exact (sep _ (f.first mu) (eq ▸ f.first mv)).elim
  · intro a i b r x l
    rcases (f.given a i).mp b with g | ⟨u,mu,rfl,rfl⟩
    · exact d.out a i g r x ((f.bytes r).mp l).1
    · exact ((f.bytes r).mp l).2 ⟨u,mu,x⟩
  · intro a i r j b e ne q x y
    rcases (f.given a i).mp b with g | ⟨u,mu,rfl,rfl⟩ <;>
      rcases (f.given r j).mp e with l | ⟨v,mv,rfl,rfl⟩
    · exact d.apart _ _ _ _ g l ne q x y
    · exact d.out _ _ g q x ((f.each v mv).2.2.2.2.2.1 q y).1
    · exact d.out _ _ l q y ((f.each u mu).2.2.2.2.2.1 q x).1
    · exact (pair mu mv).elim (fun eq => ne (congrArg Prod.fst eq)) (fun sep => sep q x y)

theorem Own.GoesOn.tidy (go : own.GoesOn h c o) (d : own.Tidy h) : own.Tidy (c :: h) := by
  cases o with
  | quiet => exact d.same go
  | system b =>
    cases b with
    | none => exact d.same go
    | gives z =>
      rcases go with ⟨_, s⟩ | ⟨_, f⟩
      · exact d.same s
      · exact f.tidy d
    | takes r =>
      by_cases e : arg 64 c.first r = 0
      · exact d.same (go.1 e)
      · exact (d.back _).congr (go.2 e).1 (go.2 e).2
    | moves r z =>
      rcases go with ⟨_, s, _⟩ | ⟨⟨_, f⟩, _⟩
      · exact d.same s
      · exact Own.New.tidy (own := own.reclaim (arg 64 c.first r)) f (d.back _)

    | told may align =>
      obtain ⟨_,_,⟨_,_,f⟩,_⟩ := go
      exact Own.NewAll.tidy (own := own.reclaimAll c.dealt.gone) f (d.backAll _)

def Own.Within (own : Own) (h : History) : Prop := ∀ q, own.bytes h q → own.whole q

theorem Own.Starts.iff (st : own.Starts bs) (q : BitVec 64) :
    own.whole q ↔ own.bytes [] q ∨ ∃ b ∈ bs, own.Block [] b.1 q := by
  cases bs with
  | nil => simpa using (show own.whole q ↔ own.bytes [] q from st q)
  | cons => exact st q

theorem Own.Starts.within (st : own.Starts bs) : own.Within [] :=
  fun q b => (st.iff q).mpr (.inl b)

theorem Own.Tidy.block_whole (d : own.Tidy h) (due : p = 0 ∨ own.Ours h p)
    (b : own.Block h p q) : own.whole q := by
  obtain ⟨i, g, x⟩ := b
  rcases due with e | ⟨j, l, w⟩
  · exact absurd e (d.pos p i g).1
  · exact w q (d.one p i j g l ▸ x)

theorem Own.Within.reclaimAll (w : own.Within h) (d : own.Tidy h)
    {may : List Place} (due : own.OwesBlock h c.first (.system (.told may align)))
    (places : ∀ p ∈ c.dealt.gone, p ≠ 0#64 ∧ ∃ x ∈ may, x.address c.first = p) :
    (own.reclaimAll c.dealt.gone).Within h := by
  rintro q (lib|⟨p,mp,b⟩)
  · exact w q lib
  · obtain ⟨_,x,mx,rfl⟩ := places p mp
    exact d.block_whole (due.1 x mx) b

theorem Own.GoesOn.within (go : own.GoesOn h c o) (d : own.Tidy h) (w : own.Within h)
    (due : own.OwesBlock h c.first o) : own.Within (c :: h) := by
  have same (e : own.Same h (c :: h)) : own.Within (c :: h) :=
    fun q b => w q ((e.1 q).mp b)
  cases o with
  | quiet => exact same go
  | system b =>
    cases b with
    | none => exact same go
    | gives z =>
      rcases go with ⟨_, s⟩ | ⟨_, f⟩
      · exact same s
      · exact fun q b => w q ((f.bytes q).mp b).1
    | takes r =>
      by_cases e : arg 64 c.first r = 0
      · exact same (go.1 e)
      · exact fun q b => (( (go.2 e).1 q).mp b).elim (w q) (d.block_whole due)
    | moves r z =>
      rcases go with ⟨_, s, _⟩ | ⟨⟨_, f⟩, _⟩
      · exact same s
      · exact fun q b => ((f.bytes q).mp b).1.elim (w q) (d.block_whole due.2)

    | told may align =>
      obtain ⟨_,places,⟨_,_,f⟩,_⟩ := go
      exact fun q b => w.reclaimAll (c := c) (align := align) d due places q ((f.bytes q).mp b).1

variable {H : Header} {a : Assumption} {E : Env}

/-- Every call has a numbered assumption, met its block obligation and updated the heap. -/
def Header.InOrder (H : Header) (own : Own) : History → Prop
  | [] => True
  | c :: h => H.InOrder own h ∧ ∃ a, H.assumed[c.number]? = some a ∧
      own.OwesBlock h c.first a.outside ∧ own.GoesOn h c a.outside

theorem Header.InOrder.tidy (ok : H.InOrder own h) (start : own.Tidy []) : own.Tidy h := by
  induction h with
  | nil => exact start
  | cons c h ih =>
    obtain ⟨prev, _, _, _, go⟩ := ok
    exact go.tidy (ih prev)

theorem Header.InOrder.within (ok : H.InOrder own h) (start : own.Tidy [])
    (st : own.Starts bs) : own.Within h := by
  induction h with
  | nil => exact st.within
  | cons c h ih =>
    obtain ⟨prev, _, _, due, go⟩ := ok
    exact go.within (prev.tidy start) (ih prev) due

theorem Header.mine_cons (hit : H.assumed[c.number]? = some a) :
    H.mine bs (c :: h) = c.new a.outside ++
      (H.mine bs h).filter (fun b => !(c.gone a.outside).contains b.1) := by
  simp only [Header.mine, Header.news, Header.still, Header.took, hit, List.append_assoc,
    List.filter_append, List.filter_filter, List.contains_append, Bool.not_or]

structure Own.Accounted (own : Own) (h : History) (bs : List (BitVec 64 × Nat)) : Prop where
  given : ∀ b ∈ bs, ∃ m, b.2 ≤ m ∧ b.1.toNat + m ≤ 2^55 ∧ own.given h b.1 m ∧
    ∀ q, Claim.bytes b.1 m q → own.whole q
  once : (bs.map Prod.fst).Nodup

theorem HeapGiven.accounted (heap : HeapGiven own E bs) (st : own.Starts bs) :
    own.Accounted [] bs := by
  refine ⟨?_, heap.once⟩
  intro b mem
  obtain ⟨_, m, le, low, g⟩ := heap.given b mem
  exact ⟨m, le, low, g, fun q x => (st.iff q).mpr (.inr ⟨b, mem, m, g, x⟩)⟩

theorem Own.Accounted.ours (l : own.Accounted h bs) (mem : (p, n) ∈ bs) : own.Ours h p := by
  obtain ⟨j, _, _, g, w⟩ := l.given _ mem
  exact ⟨j, g, w⟩

theorem Own.Accounted.keep (l : own.Accounted h bs)
    (eq : other.whole = own.whole) (g : ∀ p m, own.given h p m → other.given k p m) :
    other.Accounted k bs := by
  refine ⟨?_, l.once⟩
  intro b mem
  obtain ⟨j, le, low, had, w⟩ := l.given b mem
  exact ⟨j, le, low, g _ _ had, by rw [eq]; exact w⟩

theorem Own.Accounted.same (l : own.Accounted h bs) (s : own.Same h k) :
    own.Accounted k bs := l.keep rfl fun r j => (s.2 r j).mpr

theorem Own.Accounted.remove (l : own.Accounted h bs) (p : BitVec 64) :
    (own.reclaim p).Accounted h (bs.filter fun b => ![p].contains b.1) := by
  refine ⟨?_, (List.filter_sublist.map Prod.fst).nodup l.once⟩
  intro b mem
  obtain ⟨mem, ne⟩ := List.mem_filter.mp mem
  obtain ⟨j, le, low, g, w⟩ := l.given b mem
  exact ⟨j, le, low, ⟨g, by simpa using ne⟩, w⟩

theorem Own.New.add (f : other.New k (own.bytes h) (own.given h) t p n m al)
    (d : own.Tidy h) (l : own.Accounted h bs) (w : own.Within h)
    (eq : other.whole = own.whole) : other.Accounted k ((p, n) :: bs) := by
  have tail : other.Accounted k bs := l.keep eq fun a j g => (f.given a j).mpr (.inl g)
  constructor
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨m, f.size.1, f.size.2.2, (f.given p m).mpr (.inr ⟨rfl, rfl⟩), ?_⟩
      rw [eq]
      exact fun q x => w q (f.outOf q x)
    · exact tail.given b mem
  · refine List.nodup_cons.mpr ⟨?_, tail.once⟩
    intro mem
    obtain ⟨b, mb, e⟩ := List.mem_map.mp mem
    obtain ⟨j, _, _, g, _⟩ := l.given b mb
    change b.1 = p at e
    exact f.unused d j (e ▸ g)

theorem filter_all_blocks (bs : List (BitVec 64 × Nat)) : bs.filter (fun _ => true) = bs :=
  List.filter_eq_self.mpr fun _ _ => rfl

theorem Own.Accounted.removeAll (l : own.Accounted h bs) (ps : List (BitVec 64)) :
    (own.reclaimAll ps).Accounted h (bs.filter fun b => !ps.contains b.1) := by
  refine ⟨?_, (List.filter_sublist.map Prod.fst).nodup l.once⟩
  intro b mem
  obtain ⟨mem, ne⟩ := List.mem_filter.mp mem
  obtain ⟨j, le, low, g, w⟩ := l.given b mem
  exact ⟨j, le, low, ⟨g, by simpa using ne⟩, w⟩

theorem Own.NewAll.add (f : other.NewAll k (own.bytes h) (own.given h) t align fresh)
    (d : own.Tidy h) (l : own.Accounted h bs) (w : own.Within h)
    (eq : other.whole = own.whole) :
    other.Accounted k (fresh.map (fun b => (b.1,b.2.1)) ++ bs) := by
  constructor
  · intro b mem
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,_,le,low,_,inside,_⟩ := f.each u mu
      refine ⟨_,le,low,(f.given _ _).mpr (.inr ⟨u,mu,rfl,rfl⟩),?_⟩
      rw [eq]
      exact fun q x => w q (inside q x).1
    · exact (l.keep eq fun p j g => (f.given p j).mpr (.inl g)).given b m
  · rw [List.map_append, List.map_map, List.nodup_append]
    refine ⟨?_,l.once,?_⟩
    · rw [List.Nodup, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ f.apart
      intro a b ma mb sep same
      change a.1 = b.1 at same
      exact sep _ (f.first ma) (same.symm ▸ f.first mb)
    · intro p mp r mr same
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mp
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mr
      obtain ⟨j,_,_,g,_⟩ := l.given v mv
      change u.1 = v.1 at same
      exact f.unused d mu _ (same.symm ▸ g)

theorem Own.GoesOn.accounted (go : own.GoesOn h c o) (d : own.Tidy h) (w : own.Within h)
    (due : own.OwesBlock h c.first o) (l : own.Accounted h bs) :
    own.Accounted (c :: h) (c.new o ++
      bs.filter (fun b => !(c.gone o).contains b.1)) := by
  cases o with
  | quiet => simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack] using l.same go
  | system b =>
    cases b with
    | none => simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack] using l.same go
    | gives z =>
      rcases go with ⟨e, s⟩ | ⟨_, f⟩
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same s
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, f.some] using f.add d l w rfl
    | takes r =>
      by_cases e : arg 64 c.first r = 0
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same (go.1 e)
      · simp only [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, ite_eq_right e, List.nil_append]
        exact (l.remove _).keep rfl fun p j => ((go.2 e).2 p j).mpr
    | moves r z =>
      rcases go with ⟨e, s, _⟩ | ⟨⟨_, f⟩, _⟩
      · simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, e] using l.same s
      · have w' : (own.reclaim (arg 64 c.first r)).Within h :=
          fun q x => x.elim (w q) (d.block_whole due.2)
        have add := Own.New.add (own := own.reclaim (arg 64 c.first r)) f
          (d.back _) (l.remove _) w' rfl
        by_cases zero : arg 64 c.first r = 0
        · have clear : (bs.filter fun b => ![arg 64 c.first r].contains b.1) = bs := by
            apply List.filter_eq_self.mpr
            intro b mem
            obtain ⟨j, _, _, g, _⟩ := l.given b mem
            simpa [zero] using (d.pos _ _ g).1
          rw [clear] at add
          simpa [filter_all_blocks, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, f.some, zero] using add
        · have nz : arg 64 c.back 0 ≠ 0 := f.some
          simp only [Call.new, Call.gone, Outside.handsOut, Outside.takesBack, ite_eq_right nz,
            ite_eq_right (not_or_intro nz zero), List.singleton_append]
          exact add

    | told may align =>
      obtain ⟨_,places,⟨xs,eq,f⟩,_⟩ := go
      have add := Own.NewAll.add (own := own.reclaimAll c.dealt.gone) f
        (d.backAll _) (l.removeAll _) (w.reclaimAll (c := c) (align := align) d due places) rfl
      rw [eq] at add
      exact add

theorem Header.InOrder.mine (ok : H.InOrder own h) (heap : HeapGiven own E bs)
    (st : own.Starts bs) : own.Accounted h (H.mine bs h) := by
  induction h with
  | nil =>
    simpa [filter_all_blocks, Header.mine, Header.news, Header.still, Header.took] using heap.accounted st
  | cons c h ih =>
    obtain ⟨prev, a, hit, due, go⟩ := ok
    rw [Header.mine_cons hit]
    exact go.accounted (prev.tidy heap.tidy) (prev.within heap.tidy st) due (ih prev)

variable {s : State} {all : List Area} {size : Nat}

theorem AwayOr.split (away : AwayOr own size s bs all) (mem : InAreas all q) :
    ¬ own.whole q ∨ InBlocks bs q := by
  obtain ⟨a, ma, x⟩ := mem
  cases bs with
  | nil => exact .inl (away a ma q x)
  | cons b bs =>
    rcases away.2 a ma with far | ⟨r, mr, sub⟩
    · exact .inl (far q x)
    · exact .inr ⟨r, mr, sub q x⟩

theorem Header.took_empty (off : H.allocates = false) (h : History) : H.took h = [] := by
  induction h with
  | nil => rfl
  | cons c h ih =>
    rw [Header.took, ih, List.append_nil]
    split
    · next a e =>
      have no : a.outside.allocates = false :=
        by simpa using List.any_eq_false.mp off a (List.mem_of_getElem? e)
      cases e' : a.outside with
      | quiet => rfl
      | system b =>
        rw [e'] at no
        cases b <;> first | rfl | cases no
    · rfl

theorem scope_split (away : AwayOr own size s bs all) (mem : H.scope all bs h q) :
    ¬ own.whole q ∨ InBlocks (H.mine bs h) q := by
  unfold Header.scope at mem
  cases on : H.allocates with
  | false =>
    rw [on] at mem
    rcases away.split mem with far | ⟨b, mb, x⟩
    · exact .inl far
    · exact .inr ⟨b, List.mem_append_right _ (List.mem_filter.mpr
        ⟨mb, by simp [H.took_empty on]⟩), x⟩
  | true =>
    rw [on] at mem
    rcases mem with ⟨x, outside⟩ | hit
    · exact .inl ((away.split x).resolve_right outside)
    · exact .inr hit

theorem Own.Accounted.out (l : own.Accounted h bs) (d : own.Tidy h)
    (hit : InBlocks bs q) : ¬ own.bytes h q := by
  obtain ⟨b, mb, x⟩ := hit
  obtain ⟨j, le, _, g, _⟩ := l.given b mb
  exact d.out b.1 j g q (heap_prefix le x)

theorem scope_away (away : AwayOr own size s bs all) (heap : HeapGiven own E bs)
    (st : own.Starts bs) (ok : H.InOrder own h) (mem : H.scope all bs h q) :
    ¬ own.bytes h q := by
  rcases scope_split away mem with far | hit
  · exact fun b => far (ok.within heap.tidy st q b)
  · exact (ok.mine heap st).out (ok.tidy heap.tidy) hit

theorem scope_away_errno (away : AwayOr own size s bs all) (heap : HeapGiven own E bs)
    (st : own.Starts bs) (ok : H.InOrder own h)
    (mem : H.scope (all ++ H.errnoArea own) bs h q) (lib : own.bytes h q) :
    H.errno = true ∧ Claim.bytes own.errno 4 q := by
  have cut : InAreas (all ++ H.errnoArea own) q → InAreas all q ∨ InAreas (H.errnoArea own) q := by
    rintro ⟨a, ma, x⟩
    rcases List.mem_append.mp ma with m | m
    · exact .inl ⟨a, m, x⟩
    · exact .inr ⟨a, m, x⟩
  have hit : H.scope all bs h q ∨ InAreas (H.errnoArea own) q := by
    unfold Header.scope at mem ⊢
    cases e : H.allocates <;> rw [e] at mem
    · exact cut mem
    · rcases mem with ⟨x, no⟩ | y
      · exact (cut x).imp_left fun z => .inl ⟨z, no⟩
      · exact .inl (.inr y)
  have err := hit.resolve_left fun a => scope_away away heap st ok a lib
  cases e : H.errno <;> simp [InAreas, Header.errnoArea, e] at err ⊢
  exact err

theorem Own.Tidy.middle (d : own.Tidy h) (b : own.Block h p q) (ne : q ≠ p) :
    ¬ own.Ours h q := by
  obtain ⟨j, g, x⟩ := b
  rintro ⟨i, l, _⟩
  exact d.apart p j q i g l (Ne.symm ne) q x (heap_first q (d.pos q i l).2)

theorem Own.GoesOn.taken (go : own.GoesOn h c o)
    (took : p ∈ o.takesBack c.first c.back) (now : own.Ours (c :: h) p) :
    p ∈ (o.handsOut c.first c.back).map Prod.fst := by
  obtain ⟨j, g, _⟩ := now
  cases o with
  | quiet => cases took
  | system b =>
    cases b with
    | none | gives | told => cases took
    | takes r =>
      simp only [Outside.takesBack] at took
      split at took
      · cases took
      · next ne => exact absurd (List.mem_singleton.mp took) (((go.2 ne).2 p j).mp g).2
    | moves r z =>
      simp only [Outside.takesBack] at took
      split at took
      · cases took
      · next ne =>
        have ret : arg 64 c.back 0 ≠ 0 := fun e => ne (.inl e)
        rcases go with ⟨zero, _⟩ | ⟨⟨_, f⟩, _⟩
        · exact absurd zero ret
        · rcases (f.given p j).mp g with old | fresh
          · exact absurd (List.mem_singleton.mp took) old.2
          · rw [Outside.handsOut, ite_eq_right ret]
            exact List.mem_singleton.mpr fresh.1

theorem Own.OwesBlock.taken (due : own.OwesBlock h c.first o)
    (took : p ∈ o.takesBack c.first c.back) : own.Ours h p := by
  cases o with
  | quiet => cases took
  | system b =>
    cases b with
    | none | gives | told => cases took
    | takes r =>
      simp only [Outside.takesBack] at took
      split at took
      · cases took
      · next ne =>
        rw [List.mem_singleton.mp took]
        exact Or.resolve_left due ne
    | moves r z =>
      simp only [Outside.takesBack] at took
      split at took
      · cases took
      · next ne =>
        rw [List.mem_singleton.mp took]
        exact due.2.resolve_left fun e => ne (.inr e)

theorem Own.Tidy.same_start (d : own.Tidy h) {r : BitVec 64}
    (x : own.Block h p q) (y : own.Block h r q) : p = r := by
  obtain ⟨i, g, b⟩ := x
  obtain ⟨j, l, e⟩ := y
  exact Classical.byContradiction fun ne => d.apart _ _ _ _ g l ne q b e

theorem scope_taken (away : AwayOr own size s bs all) (heap : HeapGiven own E bs)
    (st : own.Starts bs) (ok : H.InOrder own h) (hit : H.assumed[c.number]? = some a)
    (due : own.OwesBlock h c.first a.outside)
    (took : p ∈ a.outside.takesBack c.first c.back) (old : own.Block h p q)
    (mem : H.scope all bs (c :: h) q) : InBlocks (a.outside.handsOut c.first c.back) q := by
  have d := ok.tidy heap.tidy
  have whole := d.block_whole (.inr (due.taken took)) old
  have b := (scope_split away mem).resolve_left (fun no => no whole)
  have pair : c.new a.outside = a.outside.handsOut c.first c.back ∧
      c.gone a.outside = a.outside.takesBack c.first c.back := by
    generalize a.outside = o at took ⊢
    cases o with
    | quiet => exact ⟨rfl,rfl⟩
    | system z => cases z <;> first | exact ⟨rfl,rfl⟩ | cases took
  rw [Header.mine_cons hit, pair.1, pair.2] at b
  obtain ⟨r, mr, x⟩ := b
  rcases List.mem_append.mp mr with fresh | kept
  · exact ⟨r, fresh, x⟩
  · obtain ⟨mr, no⟩ := List.mem_filter.mp kept
    obtain ⟨j, le, _, g, _⟩ := (ok.mine heap st).given r mr
    have e := d.same_start old (r := r.1) ⟨j, g, heap_prefix le x⟩
    subst p
    simp [took] at no

theorem block_unique (once : (bs.map Prod.fst).Nodup) {b b' : BitVec 64 × Nat}
    (x : b ∈ bs) (y : b' ∈ bs) (e : b.1 = b'.1) : b = b' := by
  induction bs with
  | nil => cases x
  | cons a bs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp once
    rcases List.mem_cons.mp x with rfl | mx <;> rcases List.mem_cons.mp y with rfl | my
    · rfl
    · exact absurd (List.mem_map.mpr ⟨_, my, e.symm⟩) no
    · exact absurd (List.mem_map.mpr ⟨_, mx, e⟩) no
    · exact ih tail mx my

theorem scope_requested (away : AwayOr own size s bs all) (heap : HeapGiven own E bs)
    (st : own.Starts bs) (ok : H.InOrder own h) (listed : (p, n) ∈ H.mine bs h)
    (old : own.Block h p q) (mem : H.scope all bs h q) : Claim.bytes p n q := by
  have d := ok.tidy heap.tidy
  have l := ok.mine heap st
  have whole := d.block_whole (.inr (l.ours listed)) old
  obtain ⟨b, mb, x⟩ := (scope_split away mem).resolve_left (fun no => no whole)
  obtain ⟨j, le, _, g, _⟩ := l.given b mb
  have e := d.same_start old (r := b.1) ⟨j, g, heap_prefix le x⟩
  have eq := block_unique l.once listed mb e
  subst b
  exact x

theorem past_request {i : Nat} (low : p.toNat + m ≤ 2^55) (le : n ≤ i) (lt : i < m) :
    ¬ Claim.bytes p n (p + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, e⟩
  have a := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at a
  omega

theorem scope_padding (away : AwayOr own size s bs all) (heap : HeapGiven own E bs)
    (st : own.Starts bs) (ok : H.InOrder own h) (listed : (p, n) ∈ H.mine bs h)
    (g : own.given h p m) {i : Nat} (le : n ≤ i) (lt : i < m) :
    ¬ H.scope all bs h (p + BitVec.ofNat 64 i) := by
  obtain ⟨j, _, low, gj, _⟩ := (ok.mine heap st).given _ listed
  obtain rfl := (ok.tidy heap.tidy).one p m j g gj
  exact fun mem => past_request (p := p) low le lt
    (scope_requested away heap st ok listed ⟨m, g, i, lt, rfl⟩ mem)

def renumber (number : Nat → Nat) (c : Call) : Call := { c with number := number c.number }

def joined (number : Nat → Nat) (h₀ h : History) : History :=
  h.map (renumber number) ++ h₀

/-- Only the caller's library bytes and the blocks it hands to the callee belong to whole. -/
def Own.shift (number : Nat → Nat) (h₀ : History) (own : Own)
    (handed : List (BitVec 64 × Nat) := []) : Own where
  bytes h := own.bytes (joined number h₀ h)
  given h := own.given (joined number h₀ h)
  comes h := own.comes (joined number h₀ h)
  errno := own.errno
  whole q := own.bytes h₀ q ∨ ∃ b ∈ handed, own.Block h₀ b.1 q

variable {number : Nat → Nat} {h₀ : History}

theorem joined_injective
    (inj : ∀ a ∈ h, ∀ b ∈ k, number a.number = number b.number → a.number = b.number)
    (eq : joined number h₀ h = joined number h₀ k) : h = k := by
  induction h generalizing k with
  | nil =>
    have e := List.append_cancel_right eq
    simpa using e
  | cons a h ih =>
    cases k with
    | nil => cases List.append_cancel_right eq
    | cons b k =>
      obtain ⟨head, tail⟩ := List.cons.inj eq
      have n := inj a List.mem_cons_self b List.mem_cons_self (congrArg Call.number head)
      have ab : a = b := by
        cases a
        cases b
        simp only [renumber, Call.mk.injEq] at head
        exact Call.mk.injEq .. |>.mpr ⟨n, head.2⟩
      rw [ab, ih (k := k) (fun u hu v hv => inj u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv)) tail]

theorem Own.shift_starts : (Own.shift number h₀ own bs).Starts bs := by
  cases bs with
  | nil =>
    intro q
    change own.bytes h₀ q ∨ (∃ b ∈ ([] : List (BitVec 64 × Nat)), own.Block h₀ b.1 q) ↔ own.bytes h₀ q
    simp
  | cons => exact fun _ => Iff.rfl

theorem Own.Tidy.shift (d : own.Tidy h₀) : (Own.shift number h₀ own bs).Tidy [] :=
  d.congr (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem Own.shift_whole (l : own.Accounted h₀ bs) (w : own.Within h₀)
    (d : own.Tidy h₀) (x : (Own.shift number h₀ own bs).whole q) : own.whole q := by
  rcases x with x | ⟨⟨p, n⟩, mem, block⟩
  · exact w q x
  · exact d.block_whole (.inr (l.ours mem)) block

theorem Own.shift_heap (d : own.Tidy h₀) (l : own.Accounted h₀ bs)
    (w : own.Within h₀)
    (reach : ∀ q, own.whole q → CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q) :
    HeapGiven (Own.shift number h₀ own bs) E bs := by
  refine ⟨d.shift, ?_, l.once, fun q x => reach q (Own.shift_whole l w d x)⟩
  intro b mem
  obtain ⟨j, le, low, g, _⟩ := l.given b mem
  exact ⟨(d.pos _ _ g).1, j, le, low, g⟩

theorem Header.InOrder.shift_heap (ok : H.InOrder own h₀)
    (heap : HeapGiven own E bs) (st : own.Starts bs) :
    HeapGiven (Own.shift number h₀ own (H.mine bs h₀)) E (H.mine bs h₀) :=
  Own.shift_heap (ok.tidy heap.tidy) (ok.mine heap st) (ok.within heap.tidy st) heap.reach

theorem Own.shift_steady (steady : ∀ h k, own.Same (h ++ h₀) (k ++ h₀)) :
    (Own.shift number h₀ own bs).Steady :=
  fun h k => steady (h.map (renumber number)) (k.map (renumber number))

theorem Own.shift_new {L : BitVec 64 → Prop} {G : BitVec 64 → Nat → Prop}
    (f : own.New (joined number h₀ h) L G t p n m al) :
    (Own.shift number h₀ own bs).New h L G t p n m al :=
  ⟨f.some, f.size, f.aligned, f.outOf, f.notErrno, f.bytes, f.given, f.usable⟩

theorem Own.GoesOn.shift
    (go : own.GoesOn (joined number h₀ h) (renumber number c) o) :
    (Own.shift number h₀ own bs).GoesOn h c o := by
  cases o with
  | quiet => exact go
  | system b =>
    cases b with
    | none | takes => exact go
    | gives z =>
      rcases go with fail | ⟨m, f⟩
      · exact .inl fail
      · exact .inr ⟨m, Own.shift_new (h := c :: h) f⟩
    | moves r z =>
      rcases go with fail | ⟨⟨m, f⟩, copied⟩
      · exact .inl fail
      · exact .inr ⟨⟨m, Own.shift_new (h := c :: h) f⟩, copied⟩

    | told may align =>
      obtain ⟨nd,places,⟨xs,eq,f⟩,saved⟩ := go
      exact ⟨nd,places,⟨xs,eq,⟨f.each,f.apart,f.bytes,f.given⟩⟩,saved⟩

def ExtendsPlan (plan plan' : AccessPlan) : Prop :=
  ∀ p x, plan p = some x → plan' p = some x

variable {plan plan' : AccessPlan} {P : BitVec 64 → Prop}
  {vectors : Bool} {env : History → Env} {scope : History → BitVec 64 → Prop}
  {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {Done : History → State → Prop}

theorem ExtendsPlan.recorded (ext : ExtendsPlan plan plan')
    (r : Recorded plan E P n s t) : Recorded plan' E P n s t := by
  refine ⟨r.run, fun main k => ?_⟩
  obtain ⟨xs, ks, os, path, len, each⟩ := r.visits main k
  refine ⟨xs, ks, os, path, len, fun step mem => ?_⟩
  obtain ⟨stay, walk, op, al, row, done⟩ := each step mem
  exact ⟨stay, walk, op, al, ext _ _ row, done⟩

theorem ExtendsPlan.log (ext : ExtendsPlan plan plan')
    (r : SimdRecord.Log plan E P n s t) : SimdRecord.Log plan' E P n s t := by
  refine ⟨r.run, fun main k => ?_⟩
  obtain ⟨xs, ks, os, path, len, each⟩ := r.visits main k
  refine ⟨xs, ks, os, path, len, fun step mem => ?_⟩
  obtain ⟨stay, walk, op, al, row, done⟩ := each step mem
  exact ⟨stay, walk, op, al, ext _ _ row, done⟩

theorem ExtendsPlan.run (ext : ExtendsPlan plan plan')
    (r : OwnRun vectors plan E P n s t) : OwnRun vectors plan' E P n s t := by
  cases vectors
  · exact ⟨r.1, r.2.imp ext.recorded fun x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, ext _ _ y.2.1, y.2.2⟩⟩⟩
  · exact ext.log r

/-- Passed uses Way and Returns and has no plan argument. -/
theorem ExtendsPlan.passed (ext : ExtendsPlan plan plan')
    (p : Passed fars E s h t) (r : Recorded plan E P n s t) :
    Passed fars E s h t ∧ Recorded plan' E P n s t :=
  ⟨p, ext.recorded r⟩

theorem ExtendsPlan.sure (ext : ExtendsPlan plan plan')
    (sure : Sure vectors plan env scope fars lands top Done h s) :
    Sure vectors plan' env scope fars lands top Done h s := by
  induction sure with
  | done d => exact .done d
  | own r _ ih => exact .own (ext.run r) ih
  | land l _ ih => exact .land ⟨by obtain ⟨rn, d, r⟩ := l.row; exact ⟨rn, d, r.imp (fun x => ⟨ext _ _ x.1, x.2⟩) fun x => ⟨ext _ _ x.1, x.2⟩⟩, l.step, l.there⟩ ih
  | far f x p g l d some _ ih => exact .far f x p g (fun e => ext.recorded (l e)) d some ih
  | last f p g l d x some all => exact .last f p g (fun e => ext.recorded (l e)) d x some all
  | farEnd f y x p g l d _ ih => exact .farEnd f y x p g (fun e => ext.recorded (l e)) d ih
  | lastEnd f y p g l d x all => exact .lastEnd f y p g (fun e => ext.recorded (l e)) d x all

/-- A heap before or after one call. -/
structure Heap where
  bytes : BitVec 64 → Prop
  given : BitVec 64 → Nat → Prop

def Heap.put (L : Heap) (p : BitVec 64) : Heap where
  bytes q := L.bytes q ∨ ∃ m, L.given p m ∧ Claim.bytes p m q
  given r j := L.given r j ∧ r ≠ p

def Heap.get (L : Heap) (p : BitVec 64) (m : Nat) : Heap where
  bytes q := L.bytes q ∧ ¬ Claim.bytes p m q
  given r j := L.given r j ∨ (r = p ∧ j = m ∧ 1 ≤ m)

def Heap.putAll (L : Heap) (ps : List (BitVec 64)) : Heap where
  bytes q := L.bytes q ∨ ∃ p ∈ ps, ∃ m, L.given p m ∧ Claim.bytes p m q
  given p m := L.given p m ∧ p ∉ ps

def Heap.next (L : Heap) (c : Call) (m : Nat) : Outside → Heap
  | .quiet | .system .none => L
  | .system (.gives ..) =>
    if arg 64 c.back 0 = 0 then L else L.get (arg 64 c.back 0) m
  | .system (.takes r) =>
    if arg 64 c.first r = 0 then L else L.put (arg 64 c.first r)
  | .system (.moves r _ _) =>
    if arg 64 c.back 0 = 0 then L else (L.put (arg 64 c.first r)).get (arg 64 c.back 0) m

  | .system (.told ..) => L.putAll c.dealt.gone

def Heap.after (start : Heap) (size : History → Nat) (kind : Nat → Outside) : History → Heap
  | [] => start
  | c :: h => (Heap.after start size kind h).next c (size (c :: h)) (kind c.number)

def Heap.owner (start : Heap) (size : History → Nat) (kind : Nat → Outside)
    (errno : BitVec 64) (handed : List (BitVec 64 × Nat))
    (comes : History → State → State → Dealt → Prop) : Own where
  bytes h := (start.after size kind h).bytes
  given h := (start.after size kind h).given
  errno := errno
  whole q := start.bytes q ∨ ∃ b ∈ handed, ∃ m, start.given b.1 m ∧ Claim.bytes b.1 m q
  comes := comes

/-- Conditions on the result alone, without the equations for the next heap. -/
structure Heap.Fits (L : Heap) (errno : BitVec 64) (t : State) (n m : Nat) (align : Align := .c) : Prop where
  size : n ≤ m ∧ 1 ≤ m ∧ (arg 64 t 0).toNat + m ≤ 2^55
  aligned : align.holds (arg 64 t 0).toNat n
  outOf : ∀ q, Claim.bytes (arg 64 t 0) m q → L.bytes q
  notErrno : ∀ q, Claim.bytes (arg 64 t 0) m q → ¬ Claim.bytes errno 4 q
  usable : Usable t (arg 64 t 0) n

def Heap.Allowed (L : Heap) (errno : BitVec 64) (c : Call) (m : Nat) : Outside → Prop
  | .system (.gives z al) =>
    arg 64 c.back 0 ≠ 0 → L.Fits errno c.back (z.of c.first) m al
  | .system (.moves r z al) =>
    let old := arg 64 c.first r
    if arg 64 c.back 0 = 0 then
      let block := fun q => ∃ j, L.given old j ∧ Claim.bytes old j q
      StaysFor (fun q => ¬ L.bytes q ∨ Claim.bytes errno 4 q) c.first c.back ∧ ∀ q, block q → (memory c.first q).isSome = true → memory c.back q = memory c.first q
    else
      (L.put old).Fits errno c.back (z.of c.first) m al ∧
      ∀ j, L.given old j → ∀ i < min j (z.of c.first), (memory c.first (old + BitVec.ofNat 64 i)).isSome = true →
        memory c.back (arg 64 c.back 0 + BitVec.ofNat 64 i) = memory c.first (old + BitVec.ofNat 64 i)
  | .system (.told may _) =>
    c.dealt.new = [] ∧ c.dealt.gone.Nodup ∧
    (∀ p ∈ c.dealt.gone, p ≠ 0#64 ∧ ∃ x ∈ may, x.address c.first = p) ∧
    StaysFor (fun q => (¬ L.bytes q ∧ ¬ ∃ p ∈ c.dealt.gone, ∃ j, L.given p j ∧ Claim.bytes p j q) ∨ Claim.bytes errno 4 q) c.first c.back ∧
    ∀ x ∈ may, x.address c.first ∉ c.dealt.gone →
      let block := fun q => ∃ j, L.given (x.address c.first) j ∧ Claim.bytes (x.address c.first) j q
      ∀ q, block q → (memory c.first q).isSome = true → memory c.back q = memory c.first q
  | _ => True

variable {start : Heap} {measure : History → Nat} {kind : Nat → Outside}
  {errno : BitVec 64} {comes : History → State → State → Dealt → Prop}

theorem Heap.starts : (start.owner measure kind errno bs comes).Starts bs := by
  cases bs with
  | nil =>
    intro q
    simp [Heap.owner, Heap.after]
  | cons => exact fun _ => Iff.rfl

theorem Heap.goesOn
    (allowed : (start.after measure kind h).Allowed errno c (measure (c :: h)) (kind c.number)) :
    (start.owner measure kind errno bs comes).GoesOn h c (kind c.number) := by
  let L := start.after measure kind h
  let u := start.owner measure kind errno bs comes
  have same (e : start.after measure kind (c :: h) = L) : u.Same h (c :: h) := by
    unfold Own.Same
    simp only [u, Heap.owner, e, L, iff_self, implies_true, and_self]
  have new {alignment : Align} {A : Heap} {n : Nat} (nz : arg 64 c.back 0 ≠ 0)
      (f : A.Fits errno c.back n (measure (c :: h)) alignment)
      (e : start.after measure kind (c :: h) = A.get (arg 64 c.back 0) (measure (c :: h))) :
      u.New (c :: h) A.bytes A.given c.back (arg 64 c.back 0) n (measure (c :: h)) alignment := by
    refine ⟨nz, f.size, f.aligned, f.outOf, f.notErrno, ?_, ?_, f.usable⟩
    · intro q
      simp only [u, Heap.owner, e]
      exact Iff.rfl
    · intro p j
      simp only [u, Heap.owner, e, Heap.get, f.size.2.1, and_true]
  cases e : kind c.number with
  | quiet => exact same (by rw [Heap.after, e]; rfl)
  | system b =>
    rw [e] at allowed
    cases b with
    | none => exact same (by rw [Heap.after, e]; rfl)
    | gives z =>
      by_cases ret : arg 64 c.back 0 = 0
      · exact .inl ⟨ret, same (by rw [Heap.after, e, Heap.next, ite_eq_left ret])⟩
      · exact .inr ⟨_, new ret (allowed ret) (by rw [Heap.after, e, Heap.next, ite_eq_right ret])⟩
    | takes r =>
      constructor
      · intro zero
        exact same (by rw [Heap.after, e, Heap.next, ite_eq_left zero])
      · intro nz
        have step : start.after measure kind (c :: h) = L.put (arg 64 c.first r) := by
          rw [Heap.after, e, Heap.next, ite_eq_right nz]
        constructor
        · intro q
          simp only [Heap.owner, step]
          exact Iff.rfl
        · intro p j
          simp only [Heap.owner, step]
          exact Iff.rfl
    | moves r z =>
      by_cases ret : arg 64 c.back 0 = 0
      · simp only [Heap.Allowed, ite_eq_left ret] at allowed
        exact .inl ⟨ret, same (by rw [Heap.after, e, Heap.next, ite_eq_left ret]), allowed⟩
      · simp only [Heap.Allowed, ite_eq_right ret] at allowed
        exact .inr ⟨⟨_, new ret allowed.1 (by rw [Heap.after, e, Heap.next, ite_eq_right ret])⟩, allowed.2⟩

    | told may align =>
      obtain ⟨empty,nd,places,saved⟩ := allowed
      refine ⟨nd,places,⟨[],empty.symm,?_,?_,?_,?_⟩,saved⟩
      · simp
      · simp
      · simp [Heap.owner, Heap.after, e, Heap.next, Heap.putAll, Own.Block]
      · simp [Heap.owner, Heap.after, e, Heap.next, Heap.putAll]

namespace FourBlocks
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def page (_ : Nat) : BitVec 8 := 0xA5
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor [] 4096 [1]
abbrev input (x : BitVec 64) : SynCore.Input :=
  ⟨page, (Vector.replicate 31 0).setIfInBounds 0 x, 4368, false, 0#2⟩
abbrev state (x : BitVec 64) : State := @Platform.Linked.state (input x) mapping 0
abbrev machine := Platform.Linked.outputEnv page [] 0 4096 272

theorem budget : ByteBudget machine (state 4096) 4096 272 :=
  Platform.Linked.byteBudget (d := input 4096) (m := mapping) (bytes := page) (sites := []) (ret := 0)
    0 (first := 4096) (capacity := 4096) (Platform.Linked.Mapping.output_of_pages (by decide +kernel))
    4096 272 (by decide) (by decide) (by decide +kernel) rfl

theorem read_byte : ReadOK (state 4096) (memory (state 4096)) 4096 1 0xA5 :=
  Platform.Linked.readElement (d := input 4096) mapping 0 4096 1 0xA5 rfl
    (by decide +kernel) (by decide +kernel)

theorem usable : Usable (state 4096) 4096 1 := by
  refine ⟨⟨⟨read_byte.low, read_byte.normal⟩, ?_⟩, fun i hi => budget.byte i (by omega)⟩
  intro i hi
  have e := read_byte.bytes i hi
  change (memory (state 4096) _).isSome = true
  rw [e]
  rfl

def pool : Heap where
  bytes q := (∃ i < 4, Claim.bytes (4096 + BitVec.ofNat 64 (64 * i)) 64 q) ∨ Claim.bytes 4352 4 q
  given _ _ := False

def operation (i : Nat) : Outside :=
  if i = 0 then .system (.gives (.reg 0)) else .system (.takes 0)

def library : Own := pool.owner (fun _ => 64) operation 4352 [] (fun _ _ _ _ => True)

def alloc : Call := ⟨0, state 1, state 4096, .none⟩
def fail : Call := ⟨0, state 1, state 0, .none⟩
def release : Call := ⟨1, state 4096, state 0, .none⟩

theorem initial : library.Tidy [] := by
  exact ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h,
    fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

theorem reach : HeapGiven library machine [] := by
  refine ⟨initial, nofun, .nil, ?_⟩
  intro q mem
  apply budget.inW
  change pool.bytes q ∨ (∃ b ∈ ([] : List (BitVec 64 × Nat)), _) at mem
  rcases mem with (⟨i, hi, j, hj, e⟩ | ⟨j, hj, e⟩) | ⟨_, h, _⟩
  · refine ⟨64 * i+j, by omega, ?_⟩
    rw [e, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  · refine ⟨256+j, by omega, ?_⟩
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  · cases h

theorem fits {L : Heap} (fromPool : ∀ q, Claim.bytes 4096 64 q → L.bytes q) :
    L.Fits 4352 (state 4096) 1 64 := by
  refine ⟨by decide +kernel, ?_, fromPool, ?_, usable⟩
  · intro a ma le
    simp at ma
    have : a = 1 := by omega
    subst a
    decide +kernel
  · intro q x y
    change Claim.bytes 4096 64 q at x
    obtain ⟨i, hi, rfl⟩ := x
    obtain ⟨j, hj, e⟩ := y
    have same := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4096 : BitVec 64).toNat = 4096 from rfl, show (4352 : BitVec 64).toNat = 4352 from rfl] at same
    omega

theorem first_available (q : BitVec 64) (x : Claim.bytes 4096 64 q) : pool.bytes q :=
  .inl ⟨0, by decide, by simpa using x⟩

theorem give {h : History} (avail : ∀ q, Claim.bytes 4096 64 q → library.bytes h q) :
    library.GoesOn h alloc (operation 0) := by
  apply Heap.goesOn (kind := operation) (c := alloc)
  change arg 64 (state 4096) 0 ≠ 0 →
    (pool.after (fun _ => 64) operation h).Fits 4352 (state 4096) 1 64
  exact fun _ => fits avail

theorem null (h : History) : library.GoesOn h fail (operation 0) := by
  apply Heap.goesOn (kind := operation) (c := fail)
  exact fun ne => absurd rfl ne

theorem give_new {h : History} (d : library.Tidy h) (go : library.GoesOn h alloc (operation 0)) :
    library.New (alloc :: h) (library.bytes h) (library.given h) (state 4096) 4096 1 64 := by
  have sizeEq : library.given (alloc :: h) 4096 64 := by
    change (pool.after (fun _ => 64) operation (alloc :: h)).given 4096 64
    rw [Heap.after, show operation alloc.number = .system (.gives (.reg 0)) from rfl, Heap.next, ite_eq_right (by decide +kernel : arg 64 alloc.back 0 ≠ 0)]
    exact .inr ⟨rfl, rfl, by decide⟩
  rcases go with ⟨e, _⟩ | ⟨j, f⟩
  · exact absurd e (by decide +kernel)
  · have assigned := (f.given _ _).mpr (.inr ⟨rfl, rfl⟩)
    have eq := (f.tidy d).one _ _ _ assigned sizeEq
    subst j
    exact f

theorem returns (h : History) (x : BitVec 64) :
    Returns (operation 0) machine (state 1) (state x) .none library h :=
  ⟨⟨rfl, rfl⟩, trivial, rfl⟩

open IsaWitness.Release.Export IsaWitness.Std.Translate
open IsaWitness.Std.UserView
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch

theorem same_cfg (x q : BitVec 64) :
    cfgAt (seeReset (state x)) q = cfgAt (seeReset (state 1)) q := by
  apply S3RebuildCfg.cfgAt_of_agree
  intro l hl
  have ok : S3RebuildCfg.rebuildLocs.all ReturnState.unchanged = true := by decide
  have yes := List.all_eq_true.mp ok l hl
  refine Eq.trans ?_ (LocAlg.copy_self l (seeReset (state x)).regs)
  unfold ReturnState.unchanged at yes
  split at yes <;> first | rfl | contradiction

theorem same_mem (x : BitVec 64) :
    (seeReset (state x)).mem = (seeReset (state 1)).mem := rfl

theorem kept (h : History) (x : BitVec 64) :
    Kept (operation 0) false .last (Known.contract library h .malloc) machine 0
      (state 1) (state x) library h := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_, ?_, trivial⟩
  · intro q _ normal
    simp only [ReadReadyView.NormalLeaf, same_cfg x]
    exact normal
  · intro b n _ store
    refine ⟨?_, ?_, store.low⟩
    · simp only [IsaWitness.Release.Export.KitMem.WriteNoAlias, el0ReadPA?, same_cfg x]
      exact store.alias
    · simp only [el0Write?, same_cfg x]
      exact store.wr
  · intro j hj high _
    have ne : j ≠ 0 := by omega
    change ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 x)[j] =
      ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 1)[j]
    simp [Ne.symm ne]
  · exact fun _ _ _ => rfl
  · intro q _ _ _ _
    simp only [memory, el0ReadByte?, same_cfg x]
    rfl

theorem again :
    library.GoesOn [] alloc (operation 0) ∧
    library.GoesOn [alloc] fail (operation 0) ∧ arg 64 fail.back 0 = 0 ∧
    library.OwesBlock [fail, alloc] release.first (operation 1) ∧
    library.GoesOn [fail, alloc] release (operation 1) ∧
    ¬ library.Ours [release, fail, alloc] 4096 ∧
    library.GoesOn [release, fail, alloc] alloc (operation 0) ∧
    library.New [alloc, release, fail, alloc] (library.bytes [release, fail, alloc])
      (library.given [release, fail, alloc]) (state 4096) 4096 1 64 ∧
    library.Tidy [alloc, release, fail, alloc] := by
  have one := give (h := []) first_available
  have two := null [alloc]
  have same : library.Same [alloc] [fail, alloc] := two.elim (fun e => e.2)
    (fun f => by obtain ⟨_, g⟩ := f; exact absurd rfl g.some)
  have had : library.given [fail, alloc] 4096 64 :=
    (same.2 _ _).mpr (((give_new initial one).given _ _).mpr (.inr ⟨rfl, rfl⟩))
  have due : library.OwesBlock [fail, alloc] release.first (operation 1) :=
    .inr ⟨64, had, fun q b => Or.inl (first_available q b)⟩
  have three : library.GoesOn [fail, alloc] release (operation 1) := by
    apply Heap.goesOn (kind := operation) (c := release)
    trivial
  have gone := three.2 (by decide +kernel)
  have four := give (h := [release, fail, alloc])
    (fun q b => (gone.1 q).mpr (.inr ⟨64, had, b⟩))
  have d := three.tidy (two.tidy (one.tidy initial))
  refine ⟨one, two, rfl, due, three, ?_, four, give_new d four, four.tidy d⟩
  rintro ⟨j, g, _⟩
  exact ((gone.2 _ _).mp g).2 rfl

end FourBlocks

open FourBlocks in
theorem malloc_can_give :
    ∃ (u : Own) (E : Env) (c : Call), u.Starts [] ∧ HeapGiven u E [] ∧
      arg 64 c.first 0 = 1 ∧ arg 64 c.back 0 = 4096 ∧
      Returns (.system (.gives (.reg 0))) E c.first c.back c.dealt u [] ∧
      Kept (.system (.gives (.reg 0))) false .last (Known.contract u [] .malloc) E 0 c.first c.back u [] ∧
      u.GoesOn [] c (.system (.gives (.reg 0))) ∧ u.Tidy [c] ∧
      u.New [c] (u.bytes []) (u.given []) c.back (arg 64 c.back 0) 1 64 := by
  have one := give (h := []) first_available
  exact ⟨library, machine, alloc, Heap.starts, reach, rfl, rfl, returns [] 4096, kept [] 4096,
    one, one.tidy initial, give_new initial one⟩

/-- Each start that meets the conditions of the claim has the premise `Bounded` of `OwnExists` and `OwnGives`. -/
theorem bounded_of_heap {H : Header} {own : Own} {E : Env} {bs : List (BitVec 64 × Nat)}
    (heap : HeapGiven own E bs) (st : own.Starts bs) : Bounded H own := by
  intro _ _ _ p m g whole
  have first := heap_first p (heap.tidy.pos p m g).2
  rcases (st.iff p).mp whole with lib | ⟨b,mb,block⟩
  · exact (heap.tidy.out _ _ g _ first lib).elim
  · have eq := heap.tidy.same_start (p := p) (q := p) ⟨m,g,first⟩ block
    obtain ⟨_,j,_,low,gj⟩ := heap.given b mb
    subst p
    rw [heap.tidy.one _ _ _ g gj]
    exact low

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
