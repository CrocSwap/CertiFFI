/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimTold
/-! # Continuing the library's memory past a history of answered calls
Given an `own` and a history `h` whose calls are answered (`Header.Answered`), `own_follows` builds one memory `own'` of the library with the same start that agrees with `own` on `bytes` and `given` after every suffix of `h`, allows the example's answers on the system calls of `h`, answers as in `own_exists` everywhere else, keeps `Same` over every `.quiet` call, and satisfies `Assumption.Holds` for every assumed function with system calls.
`own_follows_steps` is the same under the slightly weaker `FollowsHistory`, which does not require `how ≠ .last` on the calls of `h`; `JointClaimBothTold` uses it for the final `.told` call even when reached by a tail jump. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- One answered step of a history, without requiring `how ≠ .last`. -/
def FollowsStep (H : Header) (models : Models H.assumed) (base : BitVec 64) (E : Env) (s : State) (own : Own) (c : Call) (h : History) : Prop :=
  ∃ b x, Picks H.assumed models c.number b x ∧
    (∃ how, Owed E s b.entry how (b.entry.start base s) b.room c.first) ∧
    (b.outside ≠ .quiet → ∀ how, Owed E s b.entry how (b.entry.start base s) b.room c.first →
      Kept b.outside H.signs how (b.contract x H.caller base own h) E b.room c.first c.back own h) ∧
    own.GoesOn h c b.outside ∧ b.says.Fits base own h c.first c.back c.dealt x

/-- Every call of `h` satisfies `FollowsStep`. -/
def FollowsHistory (H : Header) (models : Models H.assumed) (base : BitVec 64) (E : Env) (s : State) (own : Own) : History → Prop
  | [] => True
  | c :: h => FollowsHistory H models base E s own h ∧ FollowsStep H models base E s own c h

theorem Header.Answered.followsHistory {H : Header} {models : Models H.assumed} {base : BitVec 64} {E : Env} {s : State} {own : Own} :
    ∀ {h : History}, H.Answered models base E s own h → FollowsHistory H models base E s own h
  | [], _ => trivial
  | _ :: _, ⟨rest, b, x, pick, ⟨how, _, owed⟩, _, kept, goes, fits⟩ =>
      ⟨rest.followsHistory, b, x, pick, ⟨how, owed⟩,
        fun sys _ _ => kept.how sys (by decide), goes, fits⟩

namespace Following

variable {H : Header} {models : Models H.assumed} {base : BitVec 64} {E : Env} {s : State}
variable {own own₁ own₂ start : Own} {h k : History} {c : Call}

/-! ## Moving properties between library memories that agree on the relevant histories -/

theorem now_eq (he : own₁.errno = own₂.errno) (hw : own₁.whole = own₂.whole)
    (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k) :
    own₁.now k = own₂.now k := by
  unfold Own.now
  rw [he, hw, hb, hg]

theorem contract_eq (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64)
    (he : own₁.errno = own₂.errno) (hw : own₁.whole = own₂.whole)
    (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k) :
    a.contract x us base own₁ k = a.contract x us base own₂ k := by
  rw [contract_now, now_eq he hw hb hg, ← contract_now]

theorem block_eq (hg : own₁.given k = own₂.given k) :
    own₁.Block k = own₂.Block k := by
  funext p q
  unfold Own.Block
  rw [hg]

theorem taken_eq (hg : own₁.given k = own₂.given k) (v : State) (o : Outside) :
    own₁.Taken k v o = own₂.Taken k v o := by
  funext q
  cases o with
  | quiet => rfl
  | system b =>
    cases b <;> simp only [Own.Taken, block_eq hg]

theorem kept_congr {o : Outside} {signs : Bool} {how : How} {ctr : Library.Contract} {room : Nat} {v t : State}
    (he : own₁.errno = own₂.errno) (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k)
    (kept : Kept o signs how ctr E room v t own₁ k) :
    Kept o signs how ctr E room v t own₂ k := by
  cases o with
  | quiet =>
    cases how with
    | last | call | inner => exact kept
  | system b =>
    have move : BackSystem ctr E room v t own₁ k (.system b) → BackSystem ctr E room v t own₂ k (.system b) := by
      intro u
      refine ⟨?_, u.sp, u.saved, u.float, u.same, u.gives⟩
      have st := u.stays
      rw [hb, taken_eq hg, he] at st
      exact st
    cases how with
    | last => exact move kept
    | call | inner => exact ⟨kept.1, move kept.2.1, kept.2.2⟩

theorem errnoGiven_congr {v : State} (he : own₁.errno = own₂.errno) (hb : own₁.bytes k = own₂.bytes k) :
    ∀ {e : Bool} {x : Errno e}, ErrnoGiven own₁ k E v e x → ErrnoGiven own₂ k E v e x
  | false, _, _ => trivial
  | true, _, g => by unfold ErrnoGiven at g ⊢; rw [← he, ← hb]; exact g

theorem finds_congr {d : Described} {v : State} {m : d.Input}
    (he : own₁.errno = own₂.errno) (hb : own₁.bytes k = own₂.bytes k)
    (f : d.Finds base own₁ k E v m) : d.Finds base own₂ k E v m :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, errnoGiven_congr he hb f.2.2.2.2.1, f.2.2.2.2.2⟩

theorem fits_congr {w : Says} {x : w.Model} {v t : State} {r : Dealt}
    (he : own₁.errno = own₂.errno) (hb : own₁.bytes k = own₂.bytes k)
    (fit : w.Fits base own₁ k v t r x) : w.Fits base own₂ k v t r x := by
  cases w with
  | library _ | described _ => trivial
  | dealing d _ =>
    intro F m f
    have := fit F m (finds_congr he.symm hb.symm f)
    rw [he] at this
    exact this

theorem new_congr {from_ : BitVec 64 → Prop} {had : BitVec 64 → Nat → Prop}
    {st : State} {addr : BitVec 64} {n m : Nat} {al : Align}
    (he : own₁.errno = own₂.errno)
    (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k)
    (nw : own₁.New k from_ had st addr n m al) : own₂.New k from_ had st addr n m al :=
  ⟨nw.some, nw.size, nw.aligned, nw.outOf, he ▸ nw.notErrno, hb ▸ nw.bytes, hg ▸ nw.given, nw.usable⟩

theorem newAll_congr {from_ : BitVec 64 → Prop} {had : BitVec 64 → Nat → Prop}
    {st : State} {align : Nat} {bs : List (BitVec 64 × Nat × Nat)}
    (he : own₁.errno = own₂.errno)
    (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k)
    (nw : own₁.NewAll k from_ had st align bs) : own₂.NewAll k from_ had st align bs :=
  ⟨he ▸ nw.each, nw.apart, hb ▸ nw.bytes, hg ▸ nw.given⟩

theorem goesOn_congr {o : Outside}
    (he : own₁.errno = own₂.errno)
    (hb : own₁.bytes k = own₂.bytes k) (hg : own₁.given k = own₂.given k)
    (hb' : own₁.bytes (c :: k) = own₂.bytes (c :: k)) (hg' : own₁.given (c :: k) = own₂.given (c :: k))
    (go : own₁.GoesOn k c o) : own₂.GoesOn k c o := by
  have same_congr : own₁.Same k (c :: k) → own₂.Same k (c :: k) := by
    intro u; unfold Own.Same at u ⊢; rw [← hb, ← hg, ← hb', ← hg']; exact u
  cases o with
  | quiet => exact same_congr go
  | system b =>
    cases b with
    | none => exact same_congr go
    | gives z al =>
      rcases go with ⟨zero, s⟩ | ⟨m, nw⟩
      · exact .inl ⟨zero, same_congr s⟩
      · refine .inr ⟨m, ?_⟩
        rw [hb, hg] at nw
        exact new_congr he hb' hg' nw
    | takes r =>
      refine ⟨fun zero => same_congr (go.1 zero), fun nz => ?_⟩
      obtain ⟨b1, g1⟩ := go.2 nz
      rw [hb, block_eq hg, hb'] at b1
      rw [hg, hg'] at g1
      exact ⟨b1, g1⟩
    | moves r z al =>
      rcases go with ⟨zero, s, st, mem⟩ | ⟨⟨m, nw⟩, cp⟩
      · rw [hb, he] at st
        rw [block_eq hg] at mem
        exact .inl ⟨zero, same_congr s, st, mem⟩
      · rw [hb, block_eq hg, hg] at nw
        rw [hg] at cp
        exact .inr ⟨⟨m, new_congr he hb' hg' nw⟩, cp⟩
    | told may align =>
      obtain ⟨nd, places, ⟨bs, map_eq, nw⟩, st, kept⟩ := go
      rw [hb, block_eq hg, hg] at nw
      rw [hb, block_eq hg, he] at st
      rw [block_eq hg] at kept
      exact ⟨nd, places, ⟨bs, map_eq, newAll_congr he hb' hg' nw⟩, st, kept⟩

/-! ## Suffixes of `h` and the combined ledger -/

theorem suffix_cons_cases {a b : Call} {xs ys : History} (hs : (a :: xs) <:+ (b :: ys)) :
    (a = b ∧ xs = ys) ∨ (a :: xs) <:+ ys := by
  obtain ⟨l, hl⟩ := hs
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hl
    exact .inl hl
  | cons x l' =>
    simp only [List.cons_append, List.cons.injEq] at hl
    exact .inr ⟨l', hl.2⟩

theorem followsHistory_step (fh : FollowsHistory H models base E s start h)
    (hs : (c :: k) <:+ h) : FollowsStep H models base E s start c k := by
  induction h with
  | nil =>
    obtain ⟨l, hl⟩ := hs
    cases l <;> cases hl
  | cons c₀ h₀ ih =>
    rcases suffix_cons_cases hs with ⟨rfl, rfl⟩ | tail
    · exact fh.2
    · exact ih fh.1 tail

open Classical in
def ledger (H : Header) (start : Own) (h : History) : History → PossibleReturn.Ledger
  | [] => (start.bytes [], start.given [])
  | c :: rest =>
    if (c :: rest) <:+ h then
      (start.bytes (c :: rest), start.given (c :: rest))
    else
      let old := ledger H start h rest
      match H.assumed[c.number]? with
      | some a => PossibleReturn.update c.first c.dealt old a.outside
      | none => old

def owner (H : Header) (start : Own) (h : History) (comes : History → State → State → Dealt → Prop) : Own :=
  ⟨fun k => (ledger H start h k).1, start.errno, fun k => (ledger H start h k).2, start.whole, comes⟩

abbrev empty : History → State → State → Dealt → Prop := fun _ _ _ _ => False

variable {rel : History → State → State → Dealt → Prop}

theorem ledger_suffix (hs : k <:+ h) : ledger H start h k = (start.bytes k, start.given k) := by
  cases k with
  | nil => rfl
  | cons c rest =>
    simp only [ledger, ite_eq_left hs]

theorem ledger_off (hnot : ¬ (c :: k) <:+ h) :
    ledger H start h (c :: k) =
      match H.assumed[c.number]? with
      | some a => PossibleReturn.update c.first c.dealt (ledger H start h k) a.outside
      | none => ledger H start h k := by
  simp only [ledger, ite_eq_right hnot]

theorem owner_bytes_suffix (hs : k <:+ h) : (owner H start h rel).bytes k = start.bytes k := by
  change (ledger H start h k).1 = start.bytes k
  rw [ledger_suffix hs]

theorem owner_given_suffix (hs : k <:+ h) : (owner H start h rel).given k = start.given k := by
  change (ledger H start h k).2 = start.given k
  rw [ledger_suffix hs]

theorem contract (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64)
    (H : Header) (start : Own) (h : History) (rel : History → State → State → Dealt → Prop) (k : History) :
    a.contract x us base (owner H start h rel) k = a.contract x us base (owner H start h empty) k :=
  contract_eq (own₁ := owner H start h rel) (own₂ := owner H start h empty) a x us base rfl rfl rfl rfl

theorem transfer {a : Assumption} {b : Blocks} {signs : Bool} {how : How} {ctr : Library.Contract} {room : Nat} {v t : State}
    (eq : a.outside = .system b)
    (kept : Kept a.outside signs how ctr E room v t (owner H start h empty) k) :
    Kept a.outside signs how ctr E room v t (owner H start h rel) k := by
  rw [eq] at kept ⊢
  exact kept_congr (own₁ := owner H start h empty) (own₂ := owner H start h rel) rfl rfl rfl kept

/-! ## Invariants preserved along `h` and off `h` -/

theorem steady_suffix (off : H.allocates = false) (fh : FollowsHistory H models base E s start h) :
    ∀ {k}, k <:+ h → start.bytes k = start.bytes [] ∧ start.given k = start.given [] := by
  induction h with
  | nil =>
    intro k hs
    obtain ⟨l, hl⟩ := hs
    cases l <;> cases k <;> simp at hl
    exact ⟨rfl, rfl⟩
  | cons c₀ h₀ ih =>
    intro k hs
    cases k with
    | nil => exact ⟨rfl, rfl⟩
    | cons c' rest =>
      rcases suffix_cons_cases hs with ⟨rfl, rfl⟩ | tail
      · obtain ⟨b, _, pick, _, _, goes, _⟩ := fh.2
        have no : b.outside.allocates = false := by
          simpa using List.any_eq_false.mp off b (List.mem_of_getElem? pick.get)
        have same : start.Same rest (c' :: rest) := by
          cases eq : b.outside with
          | quiet => rw [eq] at goes; exact goes
          | system blk =>
            rw [eq] at no goes
            cases blk <;> first | exact goes | cases no
        obtain ⟨hb, hg⟩ := ih fh.1 (List.suffix_refl rest)
        exact ⟨(funext fun q => propext (same.1 q)).trans hb,
          (funext fun p => funext fun m => propext (same.2 p m)).trans hg⟩
      · exact ih fh.1 tail

theorem steady (off : H.allocates = false) (fh : FollowsHistory H models base E s start h) :
    (owner H start h rel).Steady := by
  have fixed (k : History) : ledger H start h k = (start.bytes [], start.given []) := by
    induction k with
    | nil => rfl
    | cons c rest ih =>
      by_cases hs : (c :: rest) <:+ h
      · rw [ledger_suffix hs]
        obtain ⟨hb, hg⟩ := steady_suffix off fh hs
        rw [hb, hg]
      · rw [ledger_off hs, ih]
        split
        · next a e =>
          have no : a.outside.allocates = false := by
            simpa using List.any_eq_false.mp off a (List.mem_of_getElem? e)
          cases eq : a.outside with
          | quiet => rfl
          | system blk =>
            rw [eq] at no
            cases blk <;> first | rfl | cases no
        · rfl
  intro k₁ k₂
  unfold Own.Same owner
  simp only [fixed k₁, fixed k₂, iff_self, implies_true, and_self]

theorem goesOn_errno {o : Outside} (go : start.GoesOn k c o)
    (err : ∀ i < 4, start.bytes k (start.errno + BitVec.ofNat 64 i)) :
    ∀ i < 4, start.bytes (c :: k) (start.errno + BitVec.ofNat 64 i) := by
  intro i hi
  have inE : Claim.bytes start.errno 4 (start.errno + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
  cases o with
  | quiet => exact (go.1 _).mpr (err i hi)
  | system b =>
    cases b with
    | none => exact (go.1 _).mpr (err i hi)
    | gives z al =>
      rcases go with ⟨_, s⟩ | ⟨_, nw⟩
      · exact (s.1 _).mpr (err i hi)
      · exact (nw.bytes _).mpr ⟨err i hi, fun hq => nw.notErrno _ hq inE⟩
    | takes r =>
      by_cases zero : arg 64 c.first r = 0
      · exact ((go.1 zero).1 _).mpr (err i hi)
      · exact ((go.2 zero).1 _).mpr (.inl (err i hi))
    | moves r z al =>
      rcases go with ⟨_, s, _⟩ | ⟨⟨_, nw⟩, _⟩
      · exact (s.1 _).mpr (err i hi)
      · exact (nw.bytes _).mpr ⟨.inl (err i hi), fun hq => nw.notErrno _ hq inE⟩
    | told may align =>
      obtain ⟨_, _, ⟨_, _, nw⟩, _⟩ := go
      refine (nw.bytes _).mpr ⟨.inl (err i hi), ?_⟩
      rintro ⟨b, mb, hq⟩
      exact (nw.each b mb).2.2.2.2.2.1 _ hq |>.2 inE

theorem errno_suffix (fh : FollowsHistory H models base E s start h)
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) :
    ∀ {k}, k <:+ h → ∀ i < 4, start.bytes k (start.errno + BitVec.ofNat 64 i) := by
  induction h with
  | nil =>
    intro k hs
    obtain ⟨l, hl⟩ := hs
    cases l <;> cases k <;> simp at hl
    exact err
  | cons c₀ h₀ ih =>
    intro k hs
    cases k with
    | nil => exact err
    | cons c' rest =>
      rcases suffix_cons_cases hs with ⟨rfl, rfl⟩ | tail
      · obtain ⟨_, _, _, _, _, goes, _⟩ := fh.2
        exact goesOn_errno goes (ih fh.1 (List.suffix_refl rest))
      · exact ih fh.1 tail

theorem errno_all (fh : FollowsHistory H models base E s start h)
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (k : History) : ∀ i < 4, (owner H start h rel).bytes k (start.errno + BitVec.ofNat 64 i) := by
  induction k with
  | nil => exact err
  | cons c rest ih =>
    by_cases hs : (c :: rest) <:+ h
    · intro i hi
      rw [owner_bytes_suffix hs]
      exact errno_suffix fh err hs i hi
    · intro i hi
      change (ledger H start h (c :: rest)).1 (start.errno + BitVec.ofNat 64 i)
      rw [ledger_off hs]
      split
      · next a _ =>
        cases a.outside with
        | quiet => exact ih i hi
        | system b =>
          cases b with
          | none | gives | moves => exact ih i hi
          | told => exact .inl (ih i hi)
          | takes r =>
            simp only [PossibleReturn.update]
            split
            · exact ih i hi
            · exact .inl (ih i hi)
      · exact ih i hi

theorem tidy_suffix (fh : FollowsHistory H models base E s start h) (tidy : start.Tidy []) :
    ∀ {k}, k <:+ h → start.Tidy k := by
  induction h with
  | nil =>
    intro k hs
    obtain ⟨l, hl⟩ := hs
    cases l <;> cases k <;> simp at hl
    exact tidy
  | cons c₀ h₀ ih =>
    intro k hs
    cases k with
    | nil => exact tidy
    | cons c' rest =>
      rcases suffix_cons_cases hs with ⟨rfl, rfl⟩ | tail
      · obtain ⟨_, _, _, _, _, goes, _⟩ := fh.2
        exact goes.tidy (ih fh.1 (List.suffix_refl rest))
      · exact ih fh.1 tail

theorem tidy_all (fh : FollowsHistory H models base E s start h) (tidy : start.Tidy [])
    (k : History) : (owner H start h rel).Tidy k := by
  induction k with
  | nil => exact tidy.congr (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  | cons c rest ih =>
    by_cases hs : (c :: rest) <:+ h
    · exact (tidy_suffix fh tidy hs).congr
        (fun q => by rw [owner_bytes_suffix hs])
        (fun p m => by rw [owner_given_suffix hs])
    · have step := ledger_off (H := H) (start := start) (c := c) (k := rest) hs
      let own := owner H start h rel
      have congr_eq (eq : ledger H start h (c :: rest) = ledger H start h rest) : own.Tidy (c :: rest) :=
        ih.congr (fun q => by change (ledger H start h (c :: rest)).1 q ↔ _; rw [eq]; exact Iff.rfl)
          (fun p m => by change (ledger H start h (c :: rest)).2 p m ↔ _; rw [eq]; exact Iff.rfl)
      cases hit : H.assumed[c.number]? with
      | none =>
        simp only [hit] at step
        exact congr_eq step
      | some a =>
        simp only [hit] at step
        cases eq : a.outside with
        | quiet =>
          rw [eq] at step
          exact congr_eq step
        | system b =>
          rw [eq] at step
          cases b with
          | none | gives | moves => exact congr_eq step
          | told =>
            exact (ih.backAll c.dealt.gone).congr
              (fun q => by change (ledger H start h (c :: rest)).1 q ↔ _; rw [step]; exact Iff.rfl)
              (fun p m => by change (ledger H start h (c :: rest)).2 p m ↔ _; rw [step]; exact Iff.rfl)
          | takes r =>
            simp only [PossibleReturn.update] at step
            split at step
            · exact congr_eq step
            · exact (ih.back (arg 64 c.first r)).congr
                (fun q => by change (ledger H start h (c :: rest)).1 q ↔ _; rw [step]; exact Iff.rfl)
                (fun p m => by change (ledger H start h (c :: rest)).2 p m ↔ _; rw [step]; exact Iff.rfl)

theorem goesOn_bound {o : Outside} (go : start.GoesOn k c o)
    (prev : ∀ p m, start.given k p m → start.whole p → p.toNat + m ≤ 2^55) :
    ∀ p m, start.given (c :: k) p m → start.whole p → p.toNat + m ≤ 2^55 := by
  intro p m g wp
  cases o with
  | quiet => exact prev p m ((go.2 p m).mp g) wp
  | system b =>
    cases b with
    | none => exact prev p m ((go.2 p m).mp g) wp
    | gives z al =>
      rcases go with ⟨_, s⟩ | ⟨_, nw⟩
      · exact prev p m ((s.2 p m).mp g) wp
      · rcases (nw.given p m).mp g with old | ⟨rfl, rfl⟩
        · exact prev p m old wp
        · exact nw.size.2.2
    | takes r =>
      by_cases zero : arg 64 c.first r = 0
      · exact prev p m (((go.1 zero).2 p m).mp g) wp
      · exact prev p m (((go.2 zero).2 p m).mp g).1 wp
    | moves r z al =>
      rcases go with ⟨_, s, _⟩ | ⟨⟨_, nw⟩, _⟩
      · exact prev p m ((s.2 p m).mp g) wp
      · rcases (nw.given p m).mp g with old | ⟨rfl, rfl⟩
        · exact prev p m old.1 wp
        · exact nw.size.2.2
    | told may align =>
      obtain ⟨_, _, ⟨_, _, nw⟩, _⟩ := go
      rcases (nw.given p m).mp g with old | ⟨b, mb, rfl, rfl⟩
      · exact prev p m old.1 wp
      · exact (nw.each b mb).2.2.2.1

theorem bound_suffix (fh : FollowsHistory H models base E s start h)
    {a : Assumption} (mem : a ∈ H.assumed) (told : a.outside.isTold = true)
    (low : Bounded H start) :
    ∀ {k}, k <:+ h → ∀ p m, start.given k p m → start.whole p → p.toNat + m ≤ 2^55 := by
  induction h with
  | nil =>
    intro k hs
    obtain ⟨l, hl⟩ := hs
    cases l <;> cases k <;> simp at hl
    exact low a mem told
  | cons c₀ h₀ ih =>
    intro k hs
    cases k with
    | nil => exact low a mem told
    | cons c' rest =>
      rcases suffix_cons_cases hs with ⟨rfl, rfl⟩ | tail
      · obtain ⟨_, _, _, _, _, goes, _⟩ := fh.2
        exact goesOn_bound goes (ih fh.1 (List.suffix_refl rest))
      · exact ih fh.1 tail

theorem bound_all (fh : FollowsHistory H models base E s start h)
    {a : Assumption} (mem : a ∈ H.assumed) (told : a.outside.isTold = true)
    (low : Bounded H start) (k : History) :
    ∀ p m, (owner H start h rel).given k p m → start.whole p → p.toNat + m ≤ 2^55 := by
  induction k with
  | nil => exact low a mem told
  | cons c rest ih =>
    by_cases hs : (c :: rest) <:+ h
    · intro p m g wp
      rw [owner_given_suffix hs] at g
      exact bound_suffix fh mem told low hs p m g wp
    · intro p m g wp
      change (ledger H start h (c :: rest)).2 p m at g
      rw [ledger_off hs] at g
      apply ih p m _ wp
      split at g
      · next a' _ =>
        generalize a'.outside = o at g
        cases o with
        | quiet => exact g
        | system b =>
          cases b with
          | told => exact g.1
          | takes r =>
            simp only [PossibleReturn.update] at g
            split at g
            · exact g
            · exact g.1
          | _ => exact g
      · exact g

theorem protect (fh : FollowsHistory H models base E s start h)
    {a : Assumption} (mem : a ∈ H.assumed) (told : a.outside.isTold = true)
    (low : Bounded H start) (tidy : start.Tidy [])
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (k : History) : PossibleReturn.Protected (owner H start h rel) k := by
  have tk := tidy_all (rel := rel) fh tidy k
  have ek := errno_all (rel := rel) fh err k
  have bk := bound_all (rel := rel) fh mem told low k
  rintro p due q ⟨m, g, x⟩
  rcases due with zero | ⟨n, gn, whole⟩
  · exact absurd zero (tk.pos _ _ g).1
  have wp := whole p ⟨0, (tk.pos _ _ gn).2, by simp⟩
  constructor
  · have bound := bk p m g wp
    obtain ⟨i, hi, rfl⟩ := x
    unfold IsaWitness.Release.Export.KitMem.Untagged
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rintro ⟨i, hi, rfl⟩
    exact tk.out _ _ g _ x (ek i hi)

/-! ## `GoesOn` for `.quiet` and off-`h` calls -/

theorem quiet {j : Nat} {a : Assumption} {v t : State} {r : Dealt}
    (fh : FollowsHistory H models base E s start h)
    (hit : H.assumed[j]? = some a) (eq : a.outside = .quiet) :
    (owner H start h rel).GoesOn k ⟨j, v, t, r⟩ .quiet := by
  let c : Call := ⟨j, v, t, r⟩
  by_cases hs : (c :: k) <:+ h
  · have hsk : k <:+ h := List.IsSuffix.trans (List.suffix_cons c k) hs
    obtain ⟨b, _, pick, _, _, goes, _⟩ := followsHistory_step fh hs
    have eb : a = b := Option.some.inj (hit.symm.trans pick.get)
    subst eb
    rw [eq] at goes
    exact goesOn_congr (own₁ := start) (own₂ := owner H start h rel) rfl
      (owner_bytes_suffix hsk).symm (owner_given_suffix hsk).symm
      (owner_bytes_suffix hs).symm (owner_given_suffix hs).symm goes
  · have step : ledger H start h (c :: k) = ledger H start h k := by
      rw [ledger_off hs]
      simp only [c, hit, eq, PossibleReturn.update]
    change (owner H start h rel).Same k (c :: k)
    unfold Own.Same owner
    simp only [step, iff_self, implies_true, and_self]

theorem goes_off {j : Nat} {a : Assumption} {b : Blocks} {v t : State} {r : Dealt}
    (hnot : ¬ (⟨j, v, t, r⟩ :: k) <:+ h)
    (hit : H.assumed[j]? = some a) (eq : a.outside = .system b)
    (ok : PossibleReturn.ReplyOK v t b)
    (record : PossibleReturn.RecordOK (owner H start h rel) k v t r b)
    (safe : a.outside.isTold = true → PossibleReturn.Protected (owner H start h rel) k) :
    (owner H start h rel).GoesOn k ⟨j, v, t, r⟩ a.outside := by
  rw [eq] at safe
  have step : ledger H start h (⟨j, v, t, r⟩ :: k) =
      PossibleReturn.update v r (ledger H start h k) a.outside := by
    rw [ledger_off hnot]
    simp only [hit]
  have same (e : ledger H start h (⟨j, v, t, r⟩ :: k) = ledger H start h k) :
      (owner H start h rel).Same k (⟨j, v, t, r⟩ :: k) := by
    unfold Own.Same owner
    simp only [e, iff_self, implies_true, and_self]
  rw [eq] at step ⊢
  cases b with
  | told may align =>
    obtain ⟨e, nd, places, walk, preserved⟩ := record
    refine ⟨nd, places, ⟨[], e.symm, ?_, ?_, ?_, ?_⟩, .ofWalks walk, fun x mx _ q b _ => preserved (safe rfl) x mx q b⟩
    · simp
    · simp
    · simp [owner, step, PossibleReturn.update, PossibleReturn.reclaimList, Own.Block]
    · simp [owner, step, PossibleReturn.update, PossibleReturn.reclaimList]
  | none => exact same step
  | gives z => exact .inl ⟨ok, same step⟩
  | moves r z =>
    obtain ⟨zero, mem, walk⟩ := ok
    exact .inl ⟨zero, same step, .ofWalks walk, fun q _ _ => congrFun mem q⟩
  | takes r =>
    simp only [Own.GoesOn, PossibleReturn.update] at step ⊢
    constructor
    · intro zero
      rw [ite_eq_left zero] at step
      exact same step
    · intro nz
      rw [ite_eq_right nz] at step
      simp only [Own.Block, owner, step, iff_self, implies_true, and_self]

/-! ## The combined `comes` relation -/

def back (H : Header) (models : Models H.assumed) (base : BitVec 64)
    (start : Own) (h : History) (E : Env) (s : State) (k : History) (v t : State) (r : Dealt) : Prop :=
  let own := owner H start h empty
  ∀ j a x, Picks H.assumed models j a x → ∀ b, a.outside = .system b →
    v.regs._PC = a.entry.start base s → a.CalledFrom base v → ∀ how,
    Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own k).Owes a.room E v →
    Kept a.outside H.signs how (a.contract x H.caller base own k) E a.room v t own k ∧
    PossibleReturn.ReplyOK v t b ∧ PossibleReturn.RecordOK own k v t r b ∧
    a.says.Fits base own k v t r x

def comes (H : Header) (models : Models H.assumed) (base : BitVec 64)
    (start : Own) (h : History) (E : Env) (s : State) (k : History) (v t : State) (r : Dealt) : Prop :=
  (∃ c, (c :: k) <:+ h ∧ c.first = v ∧ c.back = t ∧ c.dealt = r ∧
    ∃ a, H.assumed[c.number]? = some a ∧ a.outside ≠ .quiet) ∨
  back H models base start h E s k v t r

end Following

/-- Continuing a library memory past any `FollowsHistory` `h`.
On every suffix of `h`, `own'` has the same `bytes` and `given` as `start`; on every system call of `h`, `own'.comes` allows the call's answer; everywhere else `own'` answers as in `own_exists` (at every owed call of a function that comes back there is a return with `ReplyOK` and `RecordOK`: NULL from a function that hands out or moves a block, no new block from `.told`). -/
theorem own_follows_replies (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State) (h : History)
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true)
    (fair : Each (fun a m => a.says.Fair m) H.assumed models)
    (safe : E.Safe)
    (code : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 →
      (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base)))
    (bound : Bounded H start)
    (distinct : H.Distinct base s)
    (tidy : H.allocates = true → start.Tidy [])
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (fh : FollowsHistory H models base E s start h) (called : ∀ c ∈ h, ∀ b, H.assumed[c.number]? = some b → b.CalledFrom base c.first) :
    ∃ own : Own,
      own.errno = start.errno ∧
      (∀ q, own.whole q ↔ start.whole q) ∧
      (∀ k, k <:+ h → (∀ q, own.bytes k q ↔ start.bytes k q) ∧ ∀ p m, own.given k p m ↔ start.given k p m) ∧
      (∀ c k, (c :: k) <:+ h → ∀ b, H.assumed[c.number]? = some b → b.outside ≠ .quiet → own.comes k c.first c.back c.dealt) ∧
      (H.allocates = false → own.Steady) ∧
      (∀ j a, H.assumed[j]? = some a → a.outside = .quiet → ∀ k v t r, own.GoesOn k ⟨j, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s
        (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      (∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 →
        ∀ how h' v, Owed E s a.entry how (a.entry.start base s) a.room v →
          a.CalledFrom base v → (a.contract x H.caller base own h').Owes a.room E v → a.says.mayEnd = false →
          ∀ b, a.outside = .system b →
            ∃ t r, Returns a.outside E v t r own h' ∧ PossibleReturn.ReplyOK v t b ∧ PossibleReturn.RecordOK own h' v t r b) := by
  let rel := Following.comes H models base start h E s
  let own := Following.owner H start h rel
  let raw := Following.owner H start h Following.empty
  have default_return : ∀ k a x, Picks H.assumed models k a x → ∀ b, a.outside = .system b →
      a.entry.start base s ≠ 0#64 → ∀ how h' v, a.CalledFrom base v →
      Owed E s a.entry how (a.entry.start base s) a.room v →
      (a.contract x H.caller base own h').Owes a.room E v → a.says.mayEnd = false →
      ∃ t r, Returns a.outside E v t r own h' ∧ PossibleReturn.ReplyOK v t b ∧ PossibleReturn.RecordOK raw h' v t r b := by
    intro k a x pick b eq there how h' v from_ owed owes stays
    have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
    have sys : a.outside ≠ .quiet := by rw [eq]; nofun
    have ce : a.contract x H.caller base own h' = a.contract x H.caller base raw h' :=
      Following.contract a x H.caller base H start h rel h'
    rw [ce] at owes
    have can : ∃ t r, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
        PossibleReturn.ReplyOK v t b ∧ PossibleReturn.RecordOK raw h' v t r b ∧
        a.says.Fits base raw h' v t r x ∧
        ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
          Kept a.outside H.signs how' (a.contract x H.caller base raw h') E a.room v t raw h' := by
      have get := fun how' o => PossibleReturn.one_record (own := raw) (h := h') (s := s) (v := v)
        PossibleReturn.plans H a x base how' mem (sound a mem) (fair.pick pick) safe eq
        (Following.errno_all fh err h') o owes stays
      by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
      · obtain ⟨how', ne, o⟩ := call
        obtain ⟨t, r, ret, kept, ok, fit, recd⟩ := get how' o
        exact ⟨t, r, ret, ok, recd, fit, fun _ _ => kept.how sys ne⟩
      · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
          fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
        obtain ⟨t, r, ret, kept, ok, fit, recd⟩ := get how owed
        exact ⟨t, r, ret, ok, recd, fit, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
    obtain ⟨t, r, ret, ok, recd, fit, kept⟩ := can
    refine ⟨t, r, ?_, ok, recd⟩
    rw [eq]
    refine ⟨ret, .inr ?_, by cases b <;> first | trivial | exact recd⟩
    intro j a' y other b' eq' pc from' how' o _
    have e : k = j := distinct.same sound pick.get other.get there (owed.pc.symm.trans pc) from_ from'
    subst j
    cases pick.same other
    have eb := Outside.system.inj (eq.symm.trans eq')
    subst b'
    exact ⟨kept how' o, ok, recd, fit⟩
  refine ⟨own, rfl, fun _ => .rfl,
    fun k hs => ⟨fun q => by rw [Following.owner_bytes_suffix hs], fun p m => by rw [Following.owner_given_suffix hs]⟩,
    fun c k hs b hit sys => .inl ⟨c, hs, rfl, rfl, rfl, b, hit, sys⟩,
    fun off => Following.steady off fh,
    fun _ _ hit eq _ _ _ _ => Following.quiet fh hit eq,
    fun touch => .of_picks _ _ _ ?_, ?_⟩
  · intro k a x pick sys there
    have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
    obtain ⟨b, eq⟩ : ∃ b, a.outside = .system b := by
      cases e : a.outside with
      | quiet => exact absurd e sys
      | system b => exact ⟨b, rfl⟩
    refine ⟨(code a mem sys there).1, (code a mem sys there).2, ?_⟩
    intro how d md h' v comes_ owed owes _
    have from_ : a.CalledFrom base v := .of_comes md comes_
    have ce : a.contract x H.caller base own h' = a.contract x H.caller base raw h' :=
      Following.contract a x H.caller base H start h rel h'
    have each : ∀ t r, Returns a.outside E v t r own h' →
        Kept a.outside H.signs how (a.contract x H.caller base own h') E a.room v t own h' ∧
        own.GoesOn h' ⟨k, v, t, r⟩ a.outside ∧ a.says.Fits base own h' v t r x := by
      intro t r ret
      let c' : Call := ⟨k, v, t, r⟩
      by_cases hs : (c' :: h') <:+ h
      · have hsh : h' <:+ h := List.IsSuffix.trans (List.suffix_cons c' h') hs
        obtain ⟨b₀, y₀, pick₀, _, kept₀, goes₀, fits₀⟩ := Following.followsHistory_step fh hs
        cases pick.same pick₀
        have hb' : start.bytes h' = own.bytes h' := (Following.owner_bytes_suffix hsh).symm
        have hg' : start.given h' = own.given h' := (Following.owner_given_suffix hsh).symm
        have hb'' : start.bytes (c' :: h') = own.bytes (c' :: h') := (Following.owner_bytes_suffix hs).symm
        have hg'' : start.given (c' :: h') = own.given (c' :: h') := (Following.owner_given_suffix hs).symm
        have ctr_eq : a.contract x H.caller base start h' = a.contract x H.caller base own h' :=
          Following.contract_eq (own₁ := start) (own₂ := own) a x H.caller base rfl rfl hb' hg'
        refine ⟨?_, ?_, ?_⟩
        · have k0 := kept₀ sys how owed
          rw [ctr_eq] at k0
          exact Following.kept_congr (own₁ := start) (own₂ := own) rfl hb' hg' k0
        · exact Following.goesOn_congr (own₁ := start) (own₂ := own) rfl hb' hg' hb'' hg'' goes₀
        · exact Following.fits_congr (own₁ := start) (own₂ := own) rfl hb' fits₀
      · rw [eq] at ret
        have hback : Following.back H models base start h E s h' v t r := by
          rcases ret.2.1 with ⟨c₀, hc₀, rfl, rfl, rfl, _⟩ | bk
          · obtain ⟨b₀, _, pick₀, ⟨how₀, owed₀⟩, _, _, _⟩ := Following.followsHistory_step fh hc₀
            have e : k = c₀.number := distinct.same sound pick.get pick₀.get there (owed.pc.symm.trans owed₀.pc) from_ (called c₀ (hc₀.subset List.mem_cons_self) b₀ pick₀.get)
            have ceq : c' = c₀ := by cases c₀; dsimp at e ⊢; subst e; rfl
            rw [ceq] at hs
            exact absurd hc₀ hs
          · exact bk
        have owes_raw : (a.contract x H.caller base raw h').Owes a.room E v := ce ▸ owes
        obtain ⟨kept_r, ok, recd, fits_r⟩ := hback k a x pick b eq owed.pc from_ how owed owes_raw
        refine ⟨?_, ?_, ?_⟩
        · rw [ce]
          exact Following.transfer eq kept_r
        · apply Following.goes_off hs pick.get eq ok (by cases b <;> exact recd)
          intro told
          apply Following.protect fh mem told bound _ err h'
          apply tidy
          apply List.any_eq_true.mpr
          refine ⟨a, mem, ?_⟩
          rw [eq] at told ⊢
          cases b <;> first | rfl | cases told
        · exact Following.fits_congr (own₁ := raw) (own₂ := own) rfl rfl fits_r
    refine ⟨Answers.of (fun stays => (default_return k a x pick b eq there how h' v from_ owed owes stays).imp fun _ => .imp fun _ => And.left) fun t' r' ret' => (each t' r' ret').1, fun t' r' ret' => ?_⟩
    rw [Nat.zero_add]
    exact ⟨(each t' r' ret').2.1, (each t' r' ret').2.2⟩
  · intro k a x pick there how h' v owed from_ owes stays b eq
    obtain ⟨t, r, ret, ok, recd⟩ := default_return k a x pick b eq there how h' v from_ owed owes stays
    exact ⟨t, r, ret, ok, by cases b <;> exact recd⟩

/-- Continuing a library memory past any `FollowsHistory` `h`.
On every suffix of `h`, `own'` has the same `bytes` and `given` as `start`; on every system call of `h`, `own'.comes` allows the call's answer; everywhere else `own'` answers as in `own_exists` (including a return with `r.new = []` at every `.told` call of a function that comes back). -/
theorem own_follows_steps (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State) (h : History)
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true)
    (fair : Each (fun a m => a.says.Fair m) H.assumed models)
    (safe : E.Safe)
    (code : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 →
      (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base)))
    (bound : Bounded H start)
    (distinct : H.Distinct base s)
    (tidy : H.allocates = true → start.Tidy [])
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (fh : FollowsHistory H models base E s start h) (called : ∀ c ∈ h, ∀ b, H.assumed[c.number]? = some b → b.CalledFrom base c.first) :
    ∃ own : Own,
      own.errno = start.errno ∧
      (∀ q, own.whole q ↔ start.whole q) ∧
      (∀ k, k <:+ h → (∀ q, own.bytes k q ↔ start.bytes k q) ∧ ∀ p m, own.given k p m ↔ start.given k p m) ∧
      (∀ c k, (c :: k) <:+ h → ∀ b, H.assumed[c.number]? = some b → b.outside ≠ .quiet → own.comes k c.first c.back c.dealt) ∧
      (H.allocates = false → own.Steady) ∧
      (∀ j a, H.assumed[j]? = some a → a.outside = .quiet → ∀ k v t r, own.GoesOn k ⟨j, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s
        (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      (∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 →
        ∀ how h' v, Owed E s a.entry how (a.entry.start base s) a.room v →
          (a.contract x H.caller base own h').Owes a.room E v → a.says.mayEnd = false →
          ∀ may align, a.outside = .system (.told may align) →
            ∃ t r, Returns a.outside E v t r own h' ∧ r.new = []) := by
  obtain ⟨own, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    own_follows_replies H models base start E s h sound fair safe code bound distinct tidy err fh called
  refine ⟨own, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro k a x pick there how h' v owed owes stays may align eq
  obtain ⟨t, r, ret, _, recd⟩ := h8 k a x pick there how h' v owed (.of_blocks (.inr (by rw [eq]; rfl))) owes stays _ eq
  exact ⟨t, r, ret, recd.1⟩

/-- A library memory can be continued past an answered history `h`. -/
theorem own_follows (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State) (h : History)
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true)
    (fair : Each (fun a m => a.says.Fair m) H.assumed models)
    (safe : E.Safe)
    (code : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 →
      (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base)))
    (bound : Bounded H start)
    (distinct : H.Distinct base s)
    (tidy : H.allocates = true → start.Tidy [])
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (ans : H.Answered models base E s start h) (called : ∀ c ∈ h, ∀ b, H.assumed[c.number]? = some b → b.CalledFrom base c.first) :
    ∃ own : Own,
      own.errno = start.errno ∧
      (∀ q, own.whole q ↔ start.whole q) ∧
      (∀ k, k <:+ h → (∀ q, own.bytes k q ↔ start.bytes k q) ∧ ∀ p m, own.given k p m ↔ start.given k p m) ∧
      (∀ c k, (c :: k) <:+ h → ∀ b, H.assumed[c.number]? = some b → b.outside ≠ .quiet → own.comes k c.first c.back c.dealt) ∧
      (H.allocates = false → own.Steady) ∧
      (∀ j a, H.assumed[j]? = some a → a.outside = .quiet → ∀ k v t r, own.GoesOn k ⟨j, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s
        (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) := by
  obtain ⟨own, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    own_follows_steps H models base start E s h sound fair safe code bound distinct tidy err ans.followsHistory called
  exact ⟨own, h1, h2, h3, h4, h5, h6, h7⟩

/-- `Passed` says of every call of the history from which place it came. -/
theorem Passed.called {H : Header} {base : BitVec 64} {E : Env} {s u : State} {own : Own} {h : History} (p : Passed (H.fars base own s) E s h u) :
    ∀ c ∈ h, ∀ b, H.assumed[c.number]? = some b → b.CalledFrom base c.first := by
  induction p with
  | start => intro c m; cases m
  | on _ _ ih => exact ih
  | @back h k f how u v t r before hit _ place goes _ ih =>
    intro c m b hb
    rcases List.mem_cons.mp m with rfl | m
    · have e : f = b.far base own s := by
        rw [Header.fars_get hb] at hit
        exact (Option.some.inj hit).symm
      subst e
      obtain ⟨d, md, e⟩ := List.mem_map.mp place
      intro only
      simp only [Assumption.onlyCalled, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at only
      obtain ⟨⟨⟨⟨⟨named, _⟩, inner⟩, jumps⟩, _⟩, _⟩ := only
      cases how with
      | inner => rw [Assumption.places, inner] at md; cases md
      | last => rw [Assumption.places, jumps] at md; cases md
      | call =>
        simp only [Assumption.far] at goes
        cases z : b.entry with
        | behind p => rw [z] at named; cases named
        | behindVar p => rw [z] at named; cases named
        | at_ p =>
          rw [z] at goes
          exact ⟨d, md, by rw [goes.link, ← e]⟩
    · exact ih c m b hb

/-! ## Transferring `Passed` and `Header.Answered` along `h` -/

theorem Passed.follows {H : Header} {base : BitVec 64} {E : Env} {s u : State} {own own' : Own} {h h' : History}
    (p : Passed (H.fars base own s) E s h' u)
    (hs : h' <:+ h)
    (comes : ∀ c k, (c :: k) <:+ h → ∀ b, H.assumed[c.number]? = some b → b.outside ≠ .quiet → own'.comes k c.first c.back c.dealt) :
    Passed (H.fars base own' s) E s h' u := by
  have inside := H.fars_inside base own own' s
  induction p with
  | start => exact .start
  | on _ w ih =>
    rw [inside] at w
    exact .on (ih hs) w
  | @back k j f how u v t r _ hit ne place go ret ih =>
    have hsk : k <:+ h := List.IsSuffix.trans (List.suffix_cons _ _) hs
    obtain ⟨b, hget, rfl⟩ := Header.fars_called hit place
    refine .back (f := Assumption.far base own' s b) (ih hsk) (Header.fars_get hget) ne place go ?_
    simp only [Assumption.far] at ret ⊢
    cases eq : b.outside with
    | quiet =>
      rw [eq] at ret
      exact ret
    | system blk =>
      rw [eq] at ret
      refine ⟨ret.1, ?_, ret.2.2⟩
      exact comes ⟨j, v, t, r⟩ k hs b hget (by rw [eq]; nofun)

theorem Header.Answered.congr {H : Header} {models : Models H.assumed} {base : BitVec 64} {E : Env} {s : State}
    {own own' : Own} {h : History}
    (he : own.errno = own'.errno) (hw : own.whole = own'.whole)
    (same : ∀ k, k <:+ h → own.bytes k = own'.bytes k ∧ own.given k = own'.given k)
    (ans : H.Answered models base E s own h) :
    H.Answered models base E s own' h := by
  induction h with
  | nil => trivial
  | cons c rest ih =>
    obtain ⟨ans_rest, b, x, pick, owed, owes, kept, goes, fits⟩ := ans
    have hs_c : (c :: rest) <:+ (c :: rest) := List.suffix_refl _
    have hs_r : rest <:+ (c :: rest) := List.suffix_cons c rest
    obtain ⟨hb_c, hg_c⟩ := same (c :: rest) hs_c
    obtain ⟨hb_r, hg_r⟩ := same rest hs_r
    have ctr : b.contract x H.caller base own rest = b.contract x H.caller base own' rest :=
      Following.contract_eq b x H.caller base he hw hb_r hg_r
    refine ⟨ih (fun k hk => same k (List.IsSuffix.trans hk hs_r)) ans_rest, b, x, pick, owed, ?_, ?_, ?_, ?_⟩
    · rw [← ctr]; exact owes
    · rw [← ctr]; exact Following.kept_congr he hb_r hg_r kept
    · exact Following.goesOn_congr he hb_r hg_r hb_c hg_c goes
    · exact Following.fits_congr he hb_r fits

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
