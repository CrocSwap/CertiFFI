/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnAll
import CertiFFI.Card.Entry.CallSafety.JointHeap
/-! `own_gives` uses Bounded and supplies one library memory for all system assumptions.
Malloc, calloc and realloc can return any fitting block or NULL.
The new memory is available at once. This says nothing about real allocators
or whether a block fits at a given program call. For quiet functions we show only `GoesOn`. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- In the state `v` a new block for `n` bytes can stand at `p`: it lies in `from_`, it meets the requested alignment, and its bytes can be read and written already. A block for 0 bytes takes one byte. -/
structure Fitting (E : Env) (from_ : BitVec 64 → Prop) (errno : BitVec 64) (v : State) (p : BitVec 64) (n : Nat) (align : Align := .c) : Prop where
  some : p ≠ 0#64
  low : p.toNat + max 1 n ≤ 2^55
  aligned : align.holds p.toNat n
  outOf : ∀ q, Claim.bytes p (max 1 n) q → from_ q
  notErrno : ∀ q, Claim.bytes p (max 1 n) q → ¬ Claim.bytes errno 4 q
  usable : Usable v p n
  reach : ∀ q, Claim.bytes p n q → CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q

/-- As `OwnExists`, with an allocator that DOES give blocks: wherever a block fits in the library's memory of that moment, a call of malloc, calloc or realloc can come back with it, and it can always come back with NULL, unless its description says "or it does not come back": such an allocator never answers NULL, and gives blocks all the same. That the block is then given out, and out of the library's memory, follows from `GoesOn` in `Holds`. -/
def OwnGives : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  Bounded H start → H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 → ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (∀ z al, a.outside = .system (.gives z al) → (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
          ∀ p, Fitting E (own.bytes h) own.errno v p (z.of v) al → ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p) ∧
        (∀ r z al, a.outside = .system (.moves r z al) → (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
          ∀ p, Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) al → ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p)

namespace Giving
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

variable {H : Header} {start own : Own} {a : Assumption} {v t s : State} {h : History}
variable {k : Nat} {b : Blocks} {base p : BitVec 64} {E : Env} {how : How}
variable {rel : History → State → State → Dealt → Prop} {spared : BitVec 64 → Prop}

def kind (H : Header) (k : Nat) : Outside :=
  match H.assumed[k]? with
  | some a => a.outside
  | none => .quiet

def amount (v : State) : Outside → Nat
  | .system (.gives z al) | .system (.moves _ z al) => max 1 (z.of v)
  | _ => 0

/- Even an impossible history must leave errno available, and the bytes in `spared`: the places of the loader's table that a first call fills. -/
open Classical in
def measure (H : Header) (start : Own) (spared : BitVec 64 → Prop) : History → Nat
  | [] => 0
  | c :: _ =>
    let m := amount c.first (kind H c.number)
    if (arg 64 c.back 0).toNat + m ≤ 2^55 ∧ (∀ q, Claim.bytes (arg 64 c.back 0) m q → ¬ Claim.bytes start.errno 4 q ∧ ¬ spared q) then m else 0

def initial (start : Own) : Heap := ⟨start.bytes [], start.given []⟩

/-- A new block shows no byte of `spared`. NULL is no block. -/
def Clear (spared : BitVec 64 → Prop) (v t : State) (o : Outside) : Prop := arg 64 t 0 ≠ 0 → ∀ q, Claim.bytes (arg 64 t 0) (amount v o) q → ¬ spared q

def owner (H : Header) (start : Own) (spared : BitVec 64 → Prop) (comes : History → State → State → Dealt → Prop) : Own :=
  { (initial start).owner (measure H start spared) (kind H) start.errno [] comes with whole := start.whole }

def pool (own : Own) (h : History) : Heap := ⟨own.bytes h, own.given h⟩

theorem step {r : Dealt} (hit : H.assumed[k]? = some a) (eq : a.outside = .system b)
    (ok : (pool (owner H start spared rel) h).Allowed start.errno ⟨k,v,t,r⟩
      (amount v (.system b)) (.system b)) (clear : Clear spared v t (.system b)) :
    (owner H start spared rel).GoesOn h ⟨k,v,t,r⟩ a.outside := by
  let c : Call := ⟨k,v,t,r⟩
  have e : kind H c.number = .system b := by simp [c, kind, hit, eq]
  have use : (pool (owner H start spared rel) h).Allowed start.errno c
      (measure H start spared (c :: h)) (kind H c.number) := by
    rw [measure, e]
    simp only [c]
    split
    · exact ok
    · next bad =>
      cases b with
      | none | takes => trivial
      | told => exact ok
      | gives z => exact fun ne => False.elim (bad ⟨(ok ne).size.2.2,fun q x => ⟨(ok ne).notErrno q x,clear ne q x⟩⟩)
      | moves r z =>
        simp only [Heap.Allowed] at ok ⊢
        split at ok <;> rename_i cond
        · rw [ite_eq_left cond]; exact ok
        · exact False.elim (bad ⟨ok.1.size.2.2,fun q x => ⟨ok.1.notErrno q x,clear cond q x⟩⟩)
  rw [eq, ← e]
  have go := Heap.goesOn (start := initial start) (kind := kind H) (measure := measure H start spared)
    (bs := []) (comes := rel) (h := h) (c := c) (errno := start.errno) use
  rw [e] at go ⊢
  have move {al : Align} {L : BitVec 64 → Prop} {G : BitVec 64 → Nat → Prop} {r : BitVec 64} {n m : Nat}
      (new : ((initial start).owner (measure H start spared) (kind H) start.errno [] rel).New
        (c :: h) L G t r n m al) : (owner H start spared rel).New (c :: h) L G t r n m al :=
    ⟨new.some, new.size, new.aligned, new.outOf, new.notErrno, new.bytes, new.given, new.usable⟩
  cases b with
  | told =>
    obtain ⟨nd,places,⟨xs,em,f⟩,saved⟩ := go
    exact ⟨nd,places,⟨xs,em,⟨f.each,f.apart,f.bytes,f.given⟩⟩,saved⟩
  | none | takes => exact go
  | gives => exact go.imp id fun ⟨m, new⟩ => ⟨m, move new⟩
  | moves => exact go.imp id fun ⟨⟨m, new⟩, copy⟩ => ⟨⟨m, move new⟩, copy⟩

theorem quiet {r : Dealt} (hit : H.assumed[k]? = some a) (eq : a.outside = .quiet) :
    (owner H start spared rel).GoesOn h ⟨k, v, t, r⟩ .quiet := by
  have e : kind H k = .quiet := by simp [kind, hit, eq]
  change (owner H start spared rel).Same h _
  simp only [Own.Same, owner, Heap.owner, Heap.after.eq_2, e, Heap.next, iff_self, implies_true, and_self]

theorem steady (off : H.allocates = false) : (owner H start spared rel).Steady := by
  have fixed (h : History) : (initial start).after (measure H start spared) (kind H) h = initial start := by
    induction h with
    | nil => rfl
    | cons c h ih =>
      rw [Heap.after, ih]
      have no : (kind H c.number).allocates = false := by
        unfold kind
        split
        · next a e => simpa using List.any_eq_false.mp off a (List.mem_of_getElem? e)
        · rfl
      cases e : kind H c.number with
      | quiet => rfl
      | system b =>
        rw [e] at no
        cases b <;> first | rfl | cases no
  intro h k
  simp only [Own.Same, owner, Heap.owner, fixed, iff_self, implies_true, and_self]

theorem errno {q : BitVec 64} (init : start.bytes [] q) (inE : Claim.bytes start.errno 4 q) :
    (owner H start spared rel).bytes h q := by
  change ((initial start).after (measure H start spared) (kind H) h).bytes q
  induction h with
  | nil => exact init
  | cons c h ih =>
    have away : ¬ Claim.bytes (arg 64 c.back 0) (measure H start spared (c :: h)) q := by
      rw [measure]
      split
      · next no => exact fun x => (no.2 q x).1 inE
      · rintro ⟨i, hi, _⟩; omega
    rw [Heap.after]
    cases kind H c.number with
    | quiet => exact ih
    | system b =>
      cases b with
      | none => exact ih
      | told => exact Or.inl ih
      | takes => rw [Heap.next]; split; exact ih; exact Or.inl ih
      | gives => rw [Heap.next]; split; exact ih; exact ⟨ih, away⟩
      | moves => rw [Heap.next]; split; exact ih; exact ⟨Or.inl ih, away⟩

/-- What is kept stays the library's in every history. -/
theorem kept {q : BitVec 64} (init : start.bytes [] q) (inK : spared q) :
    (owner H start spared rel).bytes h q := by
  change ((initial start).after (measure H start spared) (kind H) h).bytes q
  induction h with
  | nil => exact init
  | cons c h ih =>
    have away : ¬ Claim.bytes (arg 64 c.back 0) (measure H start spared (c :: h)) q := by
      rw [measure]
      split
      · next no => exact fun x => (no.2 q x).2 inK
      · rintro ⟨i, hi, _⟩; omega
    rw [Heap.after]
    cases kind H c.number with
    | quiet => exact ih
    | system b =>
      cases b with
      | none => exact ih
      | told => exact Or.inl ih
      | takes => rw [Heap.next]; split; exact ih; exact Or.inl ih
      | gives => rw [Heap.next]; split; exact ih; exact ⟨ih, away⟩
      | moves => rw [Heap.next]; split; exact ih; exact ⟨Or.inl ih, away⟩

theorem noNull (tidy : start.Tidy []) (m : Nat) : ¬ (owner H start spared rel).given h 0 m := by
  change ¬ ((initial start).after (measure H start spared) (kind H) h).given 0 m
  induction h with
  | nil => exact fun x => (tidy.pos 0 m x).1 rfl
  | cons c h ih =>
    rw [Heap.after]
    cases kind H c.number with
    | quiet => exact ih
    | system b =>
      cases b with
      | none => exact ih
      | told => exact fun x => ih x.1
      | takes => rw [Heap.next]; split; exact ih; exact fun x => ih x.1
      | gives =>
        rw [Heap.next]; split
        · exact ih
        · next ne => exact fun x => x.elim ih fun y => ne y.1.symm
      | moves =>
        rw [Heap.next]; split
        · exact ih
        · next ne => exact fun x => x.elim (fun y => ih y.1) fun y => ne y.1.symm

theorem regular (tidy : start.Tidy []) (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (low : Bounded H start) (mem : a ∈ H.assumed) (told : a.outside.isTold = true)
    {m : Nat} (g : (owner H start spared rel).given h p m) :
    1 ≤ m ∧ (start.whole p → p.toNat + m ≤ 2^55) ∧
    ∀ q, Claim.bytes p m q → ¬ Claim.bytes start.errno 4 q := by
  change ((initial start).after (measure H start spared) (kind H) h).given p m at g
  induction h with
  | nil =>
    refine ⟨(tidy.pos _ _ g).2,low a mem told _ _ g,?_⟩
    rintro q x ⟨i,hi,rfl⟩
    exact tidy.out _ _ g _ x (err i hi)
  | cons c h ih =>
    have fresh : p = arg 64 c.back 0 ∧ m = measure H start spared (c :: h) ∧ 1 ≤ measure H start spared (c :: h) →
        1 ≤ m ∧ (start.whole p → p.toNat + m ≤ 2^55) ∧
        ∀ q, Claim.bytes p m q → ¬ Claim.bytes start.errno 4 q := by
      rintro ⟨rfl,rfl,pos⟩
      rw [measure] at pos ⊢
      split at pos <;> rename_i cond
      · rw [ite_eq_left cond]
        exact ⟨pos,fun _ => cond.1,fun q x => (cond.2 q x).1⟩
      · omega
    rw [Heap.after] at g
    generalize kind H c.number = o at g
    cases o with
    | quiet => exact ih g
    | system b =>
      cases b with
      | none => exact ih g
      | told => exact ih g.1
      | takes => rw [Heap.next] at g; split at g; exact ih g; exact ih g.1
      | gives => rw [Heap.next] at g; split at g; exact ih g; exact g.elim ih fresh
      | moves => rw [Heap.next] at g; split at g; exact ih g; exact g.elim (fun t => ih t.1) fresh

theorem protect (tidy : start.Tidy []) (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i))
    (low : Bounded H start) (mem : a ∈ H.assumed) (told : a.outside.isTold = true) :
    PossibleReturn.Protected (owner H start spared rel) h := by
  rintro p due q ⟨m,g,x⟩
  rcases due with rfl | ⟨n,gn,whole⟩
  · exact (noNull tidy m g).elim
  obtain ⟨_,bound,away⟩ := regular tidy err low mem told g
  have pos := (regular tidy err low mem told gn).1
  have limit := bound (whole _ (heap_first _ pos))
  refine ⟨?_,away q x⟩
  obtain ⟨i,hi,rfl⟩ := x
  exact Library.untagged_at limit hi

abbrev empty : History → State → State → Dealt → Prop := fun _ _ _ _ => False

theorem contract (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64)
    (H : Header) (start : Own) (spared : BitVec 64 → Prop) (rel : History → State → State → Dealt → Prop) (h : History) :
    a.contract x us base (owner H start spared rel) h = a.contract x us base (owner H start spared empty) h := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d | dealing d _ => cases o with | quiet => rfl | system b => cases b <;> rfl

theorem transfer {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat}
    (eq : a.outside = .system b)
    (kept : Kept a.outside signs how c E room v t (owner H start spared empty) h) :
    Kept a.outside signs how c E room v t (owner H start spared rel) h := by
  rw [eq] at kept ⊢
  have move : BackSystem c E room v t (owner H start spared empty) h (.system b) →
      BackSystem c E room v t (owner H start spared rel) h (.system b) :=
    fun u => ⟨u.stays, u.sp, u.saved, u.float, u.same, u.gives⟩
  cases how with
  | last => exact move kept
  | call | inner => exact ⟨kept.1, move kept.2.1, kept.2.2⟩

/-- Require the return to meet every applicable promise at this program counter. -/
def back (H : Header) (models : Models H.assumed) (base : BitVec 64)
    (start : Own) (spared : BitVec 64 → Prop) (E : Env) (s : State) (h : History) (v t : State) (r : Dealt) : Prop :=
  let own := owner H start spared empty
  ∀ k a x, Picks H.assumed models k a x → ∀ b, a.outside = .system b →
    v.regs._PC = a.entry.start base s → a.CalledFrom base v → ∀ how,
    Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧
      (pool own h).Allowed own.errno ⟨k,v,t,r⟩ (amount v (.system b)) (.system b)

      ∧ a.says.Fits base own h v t r x ∧ Clear spared v t (.system b)

theorem defaultOK {r : Dealt} (ok : PossibleReturn.ReplyOK v t b)
    (recd : PossibleReturn.RecordOK own h v t r b)
    (safe : (Outside.system b).isTold = true → PossibleReturn.Protected own h) :
    (pool own h).Allowed own.errno ⟨k,v,t,r⟩ (amount v (.system b)) (.system b) := by
  cases b with
  | none | takes => trivial
  | told may align =>
    obtain ⟨em,nd,places,walk,saved⟩ := recd
    exact ⟨em,nd,places,.ofWalks walk,fun x mx _ q hq _ => saved (safe rfl) x mx q hq⟩
  | gives z => exact fun ne => False.elim (ne ok)
  | moves r z =>
    obtain ⟨zero, mem, walk⟩ := ok
    simp only [Heap.Allowed, ite_eq_left zero]
    exact ⟨.ofWalks walk, fun q _ _ => congrFun mem q⟩

theorem carry {n : Nat} (u : Usable v p n) (walk : Walks (seeReset v) (seeReset t))
    (present : ∀ i < n, (memory t (p + BitVec.ofNat 64 i)).isSome) : Usable t p n :=
  ⟨⟨⟨u.read.low, fun i hi => walk.normal (u.read.normal i hi)⟩, present⟩,
    fun i hi => (u.write i hi).carry walk⟩

def Request (own : Own) (h : History) (E : Env) (v : State) (p : BitVec 64) : Blocks → Prop
  | .gives z al => Fitting E (own.bytes h) own.errno v p (z.of v) al
  | .moves r z al => Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q)
      own.errno v p (z.of v) al
  | _ => False

def Plan (own : Own) (h : History) (E : Env) (v : State) (k : Nat) (p : BitVec 64)
    (f : Known) : Prop :=
  ∃ W : Bytes, Writable E v W ∧
    (∀ q, Untagged q →
      ¬ ((f.contract own h).Changes v q ∨ own.Taken h v (.system f.blocks) q) →
      W q = memory v q) ∧
    ∀ t : State, arg 64 t 0 = p → (∀ q, Untagged q → memory t q = W q) →
      Walks (seeReset v) (seeReset t) → (f.contract own h).Gives v t ∧
        (pool own h).Allowed own.errno ⟨k,v,t,.none⟩ (amount v (.system f.blocks)) (.system f.blocks)

variable {al : Align}

theorem fits {L : Heap} {e : BitVec 64} {n : Nat}
    (f : Fitting E L.bytes e v p n al) (eq : arg 64 t 0 = p) (use : Usable t p n) :
    L.Fits e t n (max 1 n) al := by
  subst p
  exact ⟨⟨Nat.le_max_right _ _, Nat.le_max_left _ _, f.low⟩, f.aligned, f.outOf, f.notErrno, use⟩

theorem malloc (f : Request own h E v p Known.malloc.blocks) :
    Plan own h E v k p .malloc := by
  change Fitting E (own.bytes h) own.errno v p ((Size.reg 0).of v) at f
  refine ⟨memory v, fun _ _ ne => absurd rfl ne, fun _ _ _ => rfl, ?_⟩
  intro t eq mem walk
  refine ⟨trivial, fun _ => fits (L := pool own h) f eq (carry f.usable walk ?_)⟩
  intro i hi
  rw [mem _ (Library.untagged_at f.usable.read.low hi)]
  exact f.usable.read.present i hi

def Offers (f : Known) : Prop := ∀ (own : Own) (h : History) (E : Env) (v : State) (k : Nat)
    (p : BitVec 64), (∀ m, ¬ own.given h 0 m) →
    Request own h E v p f.blocks → Plan own h E v k p f

theorem success (offers : ∀ f : Known, f.sound = true → Offers f) (H : Header) (a : Assumption) (x : a.says.Model)
    (base : BitVec 64) (how : How) (sound : Assumption.sound H a = true)
    (safe : E.Safe) (sys : a.outside = .system b)
    (no : ∀ m, ¬ own.given h 0 m) (req : Request own h E v p b)
    (o : Owed E s a.entry how (a.entry.start base s) a.room v) :
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
      Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧
      (pool own h).Allowed own.errno ⟨k,v,t,.none⟩ (amount v (.system b)) (.system b) ∧
      a.says.Fits base own h v t .none x ∧ arg 64 t 0 = p := by
  obtain ⟨e, room, cs, js, ins, ks, out, says, lends⟩ := a
  change out = .system b at sys
  subst out
  cases says with
  | described d | dealing d _ =>
    cases b with
    | none | takes | told => exact False.elim req
    | gives | moves => simp [Assumption.sound] at sound
  | library f =>
    have facts := Bool.and_eq_true_iff.mp sound
    have blocks : f.blocks = b := by
      have eq : (f.blocks == b) = true := (Bool.and_eq_true_iff.mp facts.2).2
      exact eq_of_beq eq
    have avoids : ∀ r ∈ ks, r ≠ 0 := by
      have all : ks.all (fun r => decide (r < 19) && ![0].contains r) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts.1).1).1).2
      intro r hr eq
      subst r
      have bad := List.all_eq_true.mp all 0 hr
      cases bad
    have valid : f.sound = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts.2).1).1).1
    subst b
    obtain ⟨W, writes, allowed, gives⟩ := offers f valid own h E v k p no req
    let g := v.regs.gpr.set 0 p
    have high : PreservesHigh v g := by
      intro j hj ge
      simp [g, show 0 ≠ j by omega]
    obtain ⟨t, r, _⟩ := PossibleReturn.realize safe o writes high
    have first : t.regs.gpr[0] = p := by rw [r.regs]; simp [g]
    obtain ⟨ok, answer⟩ := gives t first r.mem r.walk
    refine ⟨t, r.returned, .of_quiet _ r.returned r.kernel
      (r.kept_quiet ?_ ?_ H.signs own h room), answer, trivial, first⟩
    · exact allowed
    · refine ⟨ok, ?_, PagesStay.of_walks r.walk (r.thread.stays _ (vector_control r.fpcr r.enabled H.vectors))⟩
      intro j hj lt
      rw [r.regs]
      simp [g, Ne.symm (avoids j hj)]

def ValidRecord (b : Blocks) (r : Dealt) : Prop := match b with | .told .. => True | _ => r = .none

theorem accepts {models : Models H.assumed} {x : a.says.Model} {P : State → Prop}
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (distinct : H.Distinct base s) (pick : Picks H.assumed models k a x) (from_ : a.CalledFrom base v)
    (eq : a.outside = .system b) (there : a.entry.start base s ≠ 0#64)
    (owed : Owed E s a.entry how (a.entry.start base s) a.room v)
    (get : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
      let raw := owner H start spared empty
      ∃ t r, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
        Kept a.outside H.signs how' (a.contract x H.caller base raw h) E a.room v t raw h ∧
        (pool raw h).Allowed raw.errno ⟨k,v,t,r⟩ (amount v (.system b)) (.system b) ∧
        a.says.Fits base raw h v t r x ∧ Clear spared v t (.system b) ∧
        ValidRecord b r ∧ P t) :
    ∃ t r, Returns a.outside E v t r (owner H start spared (back H models base start spared E s)) h ∧ P t := by
  let raw := owner H start spared empty
  have sys : a.outside ≠ .quiet := by simp [eq]
  have can : ∃ t r, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
      ((pool raw h).Allowed raw.errno ⟨k,v,t,r⟩ (amount v (.system b)) (.system b) ∧
        a.says.Fits base raw h v t r x ∧ Clear spared v t (.system b) ∧
        ValidRecord b r ∧ P t) ∧
      ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
        Kept a.outside H.signs how' (a.contract x H.caller base raw h) E a.room v t raw h := by
    by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
    · obtain ⟨how', ne, o⟩ := call
      obtain ⟨t, r, ret, kept, ok⟩ := get how' o
      exact ⟨t, r, ret, ok, fun _ _ => kept.how sys ne⟩
    · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
        fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
      obtain ⟨t, r, ret, kept, ok⟩ := get how owed
      exact ⟨t, r, ret, ok, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
  obtain ⟨t, r, ret, ⟨ok, fit, clear, valid, goal⟩, kept⟩ := can
  refine ⟨t, r, ?_, goal⟩
  rw [eq]
  refine ⟨ret, ?_, by cases b <;> exact valid⟩
  intro j a' y other b' eq' pc from' how' o _
  have e : k = j := distinct.same sound pick.get other.get there (owed.pc.symm.trans pc) from_ from'
  subst j
  cases pick.same other
  have eb := Outside.system.inj (eq.symm.trans eq')
  subst b'
  exact ⟨kept how' o, ok, fit, clear⟩

theorem fill {L : BitVec 64 → Prop} {e : BitVec 64} {n : Nat}
    (f : Fitting E L e v p n al)
    (source : Nat → Option (BitVec 8)) (total : ∀ i < n, (source i).isSome) :
    ∃ W : Bytes, Writable E v W ∧ (∀ q, ¬ L q → W q = memory v q) ∧
      ∀ t : State, (∀ q, Untagged q → memory t q = W q) → Walks (seeReset v) (seeReset t) →
        Usable t p n ∧ ∀ i < n, memory t (p + BitVec.ofNat 64 i) = source i := by
  classical
  let W : Bytes := fun q => if Claim.bytes p n q then source (q.toNat - p.toNat) else memory v q
  have outside (q) (no : ¬ Claim.bytes p n q) : W q = memory v q := ite_eq_right no
  have inside (i) (hi : i < n) : W (p + BitVec.ofNat 64 i) = source i := by
    have hit : Claim.bytes p n (p + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    have low := f.usable.read.low
    unfold W
    rw [ite_eq_left hit, BitVec.toNat_add, BitVec.toNat_ofNat]
    congr 1
    omega
  refine ⟨W, ?_, fun q no => outside q fun hit =>
    no (f.outOf q (heap_prefix (Nat.le_max_right _ _) hit)), ?_⟩
  · intro q low diff
    have hit : Claim.bytes p n q := Classical.byContradiction fun no => diff (outside q no)
    refine ⟨?_, p, n, ⟨f.usable.read.toNormal, f.usable.write, ?_⟩, hit⟩
    obtain ⟨i, hi, rfl⟩ := hit
    rw [inside i hi]
    exact total i hi
    rintro x ⟨j, hj, tag⟩
    obtain ⟨y, hy, eq⟩ := f.reach _ ⟨j, hj, rfl⟩
    exact ⟨y, hy, Eq.trans tag eq⟩
  · intro t mem walk
    have written (i) (hi : i < n) : memory t (p + BitVec.ofNat 64 i) = source i :=
      (mem _ (Library.untagged_at f.usable.read.low hi)).trans (inside i hi)
    refine ⟨carry f.usable walk ?_, written⟩
    intro i hi
    rw [written i hi]
    exact total i hi

theorem calloc : Offers .calloc := by
  intro own h E v k p _ f
  change Fitting E (own.bytes h) own.errno v p ((Size.times 0 1).of v) at f
  obtain ⟨W, writes, same, get⟩ := fill f (fun _ => some 0) (fun _ _ => rfl)
  refine ⟨W, writes, fun q _ no => same q fun l => no (.inl l), ?_⟩
  intro t eq mem walk
  obtain ⟨use, zeros⟩ := get t mem walk
  refine ⟨Or.inr ?_, fun _ => fits (L := pool own h) f eq use⟩
  rw [eq]
  exact zeros

/-- All reads use the incoming memory, even when the two blocks overlap. -/
theorem moved (z : Size) (g : Known) (blocks : g.blocks = .moves 0 z)
    (is : ∀ own h, g.contract own h = ⟨fun _ _ _ => True, fun _ => own.bytes h, fun _ _ => True⟩) : Offers g := by
  classical
  intro own h E v k p noNull f
  rw [blocks] at f
  unfold Plan
  rw [is, blocks]
  let old := arg 64 v 0
  let n := z.of v
  let L := (pool own h).put old
  change Fitting E L.bytes own.errno v p n at f
  let before (i : Nat) := memory v (old + BitVec.ofNat 64 i)
  let copy (i : Nat) := (∃ m, own.given h old m ∧ i < m) ∧ (before i).isSome = true
  let source (i : Nat) := if copy i then before i else memory v (p + BitVec.ofNat 64 i)
  have total (i) (hi : i < n) : (source i).isSome := by
    unfold source
    split
    · next yes => exact yes.2
    · exact f.usable.read.present i hi
  obtain ⟨W, writes, same, get⟩ := fill f source total
  refine ⟨W, writes, ?_, ?_⟩
  · intro q _ no
    apply same q
    rintro (lib | block)
    · exact no (.inl lib)
    · have nz : old ≠ 0 := by
        obtain ⟨m, given, _⟩ := block
        change own.given h old m at given
        intro zero
        rw [zero] at given
        exact noNull m given
      exact no (.inr ⟨nz, block⟩)
  · intro t eq mem walk
    obtain ⟨use, bytes⟩ := get t mem walk
    have ne : arg 64 t 0 ≠ 0 := eq ▸ f.some
    refine ⟨trivial, ?_⟩
    simp only [Heap.Allowed, ite_eq_right ne]
    refine ⟨fits (L := L) f eq use, ?_⟩
    intro j given i hi read
    have yes : copy i := ⟨⟨j, given, (Nat.lt_min.mp hi).1⟩, read⟩
    rw [eq, bytes i (Nat.lt_min.mp hi).2]
    exact ite_eq_left yes

theorem realloc : Offers .realloc := moved (.reg 1) _ rfl fun _ _ => rfl
theorem reallocarray : Offers .reallocarray := moved (.times 1 2) _ rfl fun _ _ => rfl

theorem customGive (z : Size) (al : Align) (zeros e : Bool) : Offers (.allocator (.gives z al) zeros e) := by
  intro own h E v k p _ f
  change Fitting E (own.bytes h) own.errno v p (z.of v) al at f
  obtain ⟨W, writes, same, get⟩ := fill f (fun _ => some 0) (fun _ _ => rfl)
  refine ⟨W, writes, fun q _ no => same q fun l => no (.inl (by cases e <;> exact l)), ?_⟩
  intro t eq mem walk
  obtain ⟨use, zeros⟩ := get t mem walk
  have all : ∀ i < z.of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8 := by
    rw [eq]
    exact zeros
  refine ⟨?_, fun _ => fits (L := pool own h) f eq use⟩
  cases e with
  | false => exact fun _ => .inr all
  | true => exact ⟨eq ▸ f.some, fun _ => all⟩

/-- All reads use the incoming memory, even when the two blocks overlap. -/
theorem customMove (r : Nat) (z : Size) (al : Align) (e : Bool) : Offers (.allocator (.moves r z al) false e) := by
  classical
  intro own h E v k p noNull f
  let old := arg 64 v r
  let n := z.of v
  let L := (pool own h).put old
  change Fitting E L.bytes own.errno v p n al at f
  let before (i : Nat) := memory v (old + BitVec.ofNat 64 i)
  let copy (i : Nat) := (∃ m, own.given h old m ∧ i < m) ∧ (before i).isSome = true
  let source (i : Nat) := if copy i then before i else memory v (p + BitVec.ofNat 64 i)
  have total (i) (hi : i < n) : (source i).isSome := by
    unfold source
    split
    · next yes => exact yes.2
    · exact f.usable.read.present i hi
  obtain ⟨W, writes, same, get⟩ := fill f source total
  refine ⟨W, writes, ?_, ?_⟩
  · intro q _ no
    apply same q
    rintro (lib | block)
    · exact no (.inl (by cases e <;> exact lib))
    · have nz : old ≠ 0 := by
        obtain ⟨m, given, _⟩ := block
        change own.given h old m at given
        intro zero
        rw [zero] at given
        exact noNull m given
      exact no (.inr ⟨nz, block⟩)
  · intro t eq mem walk
    obtain ⟨use, bytes⟩ := get t mem walk
    have ne : arg 64 t 0 ≠ 0 := eq ▸ f.some
    refine ⟨by cases e with | false => exact fun no => Bool.noConfusion no | true => exact ⟨ne, fun no => Bool.noConfusion no⟩, ?_⟩
    simp only [Known.blocks, Heap.Allowed, ite_eq_right ne]
    refine ⟨fits (L := L) f eq use, ?_⟩
    intro j given i hi read
    have yes : copy i := ⟨⟨j, given, (Nat.lt_min.mp hi).1⟩, read⟩
    rw [eq, bytes i (Nat.lt_min.mp hi).2]
    exact ite_eq_left yes

theorem plans (calloc : Offers .calloc) (realloc : Offers .realloc) (f : Known) (valid : f.sound = true) : Offers f := by
  intro own h E v k p no req
  cases f with
  | malloc => exact malloc req
  | calloc => exact calloc own h E v k p no req
  | realloc => exact realloc own h E v k p no req
  | reallocarray => exact reallocarray own h E v k p no req
  | allocator b zeros e =>
    cases b with
    | none | takes | told => exact False.elim req
    | gives z align => exact customGive z align zeros e own h E v k p no req
    | moves r z align =>
      cases zeros with
      | true => simp [Known.sound] at valid
      | false => exact customMove r z align e own h E v k p no req
  | _ => exact False.elim req

def GivesPointer : Blocks → Prop
  | .gives .. | .moves .. => True
  | _ => False

def Provides (H : Header) (models : Models H.assumed) (base : BitVec 64) (own : Own)
    (E : Env) (s : State) : Prop :=
  ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 →
    ∀ how h v, a.CalledFrom base v → Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    ∀ b, a.outside = .system b →
      (∀ t r, Returns a.outside E v t r own h → own.GoesOn h ⟨k,v,t,r⟩ a.outside) ∧
      (a.says.mayEnd = false → ∃ t r, Returns a.outside E v t r own h ∧ PossibleReturn.ReplyOK v t b) ∧
      ∀ p, (a.says.mayEnd = false ∧ p = 0#64 ∧ GivesPointer b ∨ Request own h E v p b) →
        ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p

/-- `Provides`, but only for blocks that show no byte of `spared`. -/
def ProvidesKept (H : Header) (models : Models H.assumed) (base : BitVec 64) (own : Own) (spared : BitVec 64 → Prop)
    (E : Env) (s : State) : Prop :=
  ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 →
    ∀ how h v, a.CalledFrom base v → Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    ∀ b, a.outside = .system b →
      (∀ t r, Returns a.outside E v t r own h → own.GoesOn h ⟨k,v,t,r⟩ a.outside) ∧
      (a.says.mayEnd = false → ∃ t r, Returns a.outside E v t r own h ∧ PossibleReturn.ReplyOK v t b) ∧
      ∀ p, (a.says.mayEnd = false ∧ p = 0#64 ∧ GivesPointer b ∨ Request own h E v p b ∧ ∀ q, Claim.bytes p (amount v (.system b)) q → ¬ spared q) →
        ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p

theorem ProvidesKept.none {H : Header} {models : Models H.assumed} {base : BitVec 64} {own : Own} {E : Env} {s : State}
    (all : ProvidesKept H models base own (fun _ => False) E s) : Provides H models base own E s := by
  intro k a x pick there how h v from_ owed owes b eq
  obtain ⟨go, null, fit⟩ := all k a x pick there how h v from_ owed owes b eq
  exact ⟨go, null, fun p req => fit p (req.imp id fun f => ⟨f, fun _ _ => id⟩)⟩

end Giving

/-- The return guarantee needs fitting only at nonzero addresses.
`Giving.Provides` also records `GoesOn` for every such call, including NULL returns. -/
def OwnGives' : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  Bounded H start → H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      Giving.Provides H models base own E s

/-- The same, and the bytes of `spared` stay the library's in every history. -/
def OwnGivesKept' : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (spared : BitVec 64 → Prop) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  Bounded H start → H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      (∀ q, start.bytes [] q → spared q → ∀ h, own.bytes h q) ∧ Giving.ProvidesKept H models base own spared E s

namespace Giving

theorem together (offers : ∀ f : Known, f.sound = true → Offers f) : OwnGivesKept' := by
  intro H models base start spared E s sound fair _ safe code bound distinct tidy err
  let rel := back H models base start spared E s
  let own := owner H start spared rel
  let raw := owner H start spared empty
  have returns : ProvidesKept H models base own spared E s := by
    intro k a x pick there how h v from_ owed owes b eq
    have mem := List.mem_of_getElem? pick.get
    rw [show a.contract x H.caller base own h = a.contract x H.caller base raw h from
      contract a x H.caller base H start spared rel h] at owes
    have fallback (stays : a.says.mayEnd = false) : ∃ t r, Returns a.outside E v t r own h ∧ PossibleReturn.ReplyOK v t b := by
      apply accepts (start := start) (spared := spared) (h := h) sound distinct pick from_ eq there owed
      intro how' o
      obtain ⟨t, r, ret, kept, ok, fit, recd⟩ := PossibleReturn.one_record (own := raw) (h := h)
        PossibleReturn.plans H a x base how' mem (sound a mem) (fair.pick pick) safe eq
        (fun i hi => errno (err i hi) ⟨i, hi, rfl⟩) o owes stays
      have valid : (Outside.system b).isTold = true → PossibleReturn.Protected raw h := by
        intro told
        apply protect _ err bound mem (eq.symm ▸ told)
        apply tidy
        refine List.any_eq_true.mpr ⟨a,mem,?_⟩
        rw [eq]
        cases b <;> first | rfl | cases told
      have clear : Clear spared v t (.system b) := by
        intro ne q x
        cases b with
        | gives => exact absurd ok ne
        | moves => exact absurd ok.1 ne
        | none | takes | told => obtain ⟨i,hi,_⟩ := x; exact absurd hi (Nat.not_lt_zero i)
      exact ⟨t,r,ret,kept,defaultOK ok recd valid,fit,clear,by cases b <;> first | trivial | exact recd,ok⟩
    refine ⟨?_, fallback, ?_⟩
    · intro t r ret
      rw [eq] at ret
      have came : rel h v t r := ret.2.1
      have all := came k a x pick b eq owed.pc from_ how owed owes
      exact step pick.get eq all.2.1 all.2.2.2
    · intro p request
      rcases request with ⟨stays, zero, pointer⟩ | ⟨req, away⟩
      · subst p
        obtain ⟨t, r, ret, ok⟩ := fallback stays
        refine ⟨t, r, ret, ?_⟩
        cases b with
        | gives => exact ok
        | moves => exact ok.1
        | none | takes | told => exact False.elim pointer
      have on : H.allocates = true := by
        refine List.any_eq_true.mpr ⟨a, mem, ?_⟩
        rw [eq]
        cases b with
        | gives | moves => rfl
        | none | takes | told => exact False.elim req
      apply accepts (start := start) (spared := spared) (h := h) sound distinct pick from_ eq there owed
      intro how' o
      have req' : Request raw h E v p b := by cases b <;> exact req
      obtain ⟨t,ret,kept,ok,fit,first⟩ := success (k := k) (own := raw) (h := h) offers H a x base how' (sound a mem) safe eq
        (noNull (tidy on)) req' o
      exact ⟨t,.none,ret,kept,ok,fit,fun _ => by rw [first]; exact away,by cases b <;> first | rfl | trivial,first⟩
  refine ⟨own, rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl, fun off => steady off,
    fun _ _ hit eq _ _ _ _ => quiet hit eq, fun touch => .of_picks _ _ _ ?_, fun q init inK h => kept init inK, returns⟩
  intro k a x pick sys there
  have mem := List.mem_of_getElem? pick.get
  obtain ⟨b, eq⟩ : ∃ b, a.outside = .system b := by
    cases e : a.outside with
    | quiet => exact absurd e sys
    | system b => exact ⟨b, rfl⟩
  refine ⟨(code a mem sys there).1, (code a mem sys there).2, ?_⟩
  intro how d md h v comes_ owed owes _
  have from_ : a.CalledFrom base v := .of_comes md comes_
  obtain ⟨go, some, _⟩ := returns k a x pick there how h v from_ owed owes b eq
  rw [Nat.zero_add]
  have ce : a.contract x H.caller base own h = a.contract x H.caller base raw h :=
    contract a x H.caller base H start spared rel h
  rw [ce] at owes ⊢
  refine ⟨Answers.of (fun stays => (some stays).imp fun _ => .imp fun _ => And.left) ?_, ?_⟩
  · intro u z ru
    rw [eq] at ru
    have came : rel h v u z := ru.2.1
    exact transfer eq (came k a x pick b eq owed.pc from_ how owed owes).1
  · intro u z ru
    refine ⟨go u z ru,?_⟩
    rw [eq] at ru
    have came : rel h v u z := ru.2.1
    have fit := (came k a x pick b eq owed.pc from_ how owed owes).2.2.1
    obtain ⟨_,_,_,_,_,_,_,w⟩ := a
    cases w <;> exact fit

theorem result (all : OwnGives') : OwnGives := by
  intro H models base start E s sound fair placed safe code bound distinct tidy err
  obtain ⟨own, e, w, l, g, fixed, quiet, holds, returns⟩ :=
    all H models base start E s sound fair placed safe code bound distinct tidy err
  refine ⟨own, e, w, l, g, fixed, quiet, holds, ?_⟩
  intro k a x pick there how h v owed owes
  have give := fun b (eq : a.outside = .system b) (deals : a.outside.allocates = true) => returns k a x pick there how h v (.of_blocks (.inl deals)) owed owes b eq
  constructor
  · intro z al eq
    exact ⟨by have some := (give _ eq (by rw [eq]; rfl)).2.1; split <;> first | trivial | exact some ‹_›, fun p f => (give _ eq (by rw [eq]; rfl)).2.2 p (.inr f)⟩
  · intro r z al eq
    obtain ⟨_, some, fit⟩ := give _ eq (by rw [eq]; rfl)
    exact ⟨by split <;> first | trivial | exact (some ‹_›).imp fun _ => .imp fun _ y => ⟨y.1, y.2.1⟩, fun p f => fit p (.inr f)⟩

end Giving

theorem own_gives_kept' : OwnGivesKept' := Giving.together (Giving.plans Giving.calloc Giving.realloc)

theorem own_gives' : OwnGives' := by
  intro H models base start E s sound fair placed safe code bound distinct tidy err
  obtain ⟨own, e, w, l, g, fixed, quiet, holds, _, returns⟩ := own_gives_kept' H models base start (fun _ => False) E s sound fair placed safe code bound distinct tidy err
  exact ⟨own, e, w, l, g, fixed, quiet, holds, returns.none⟩

theorem own_gives : OwnGives := Giving.result own_gives'



/-- For malloc and calloc, with bytes `spared` of the library that no call hands out: they stay the library's in every history. A block fits if it shows none of them. -/
theorem own_gives_kept (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (spared : BitVec 64 → Prop) (E : Env) (s : State) (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true)
    (fair : Each (fun a m => a.says.Fair m) H.assumed models) (placed : Placed base) (safe : E.Safe)
    (code : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base)))
    (bound : Bounded H start) (distinct : H.Distinct base s) (tidy : H.allocates = true → start.Tidy []) (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) :
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧
      (∀ q, start.bytes [] q → spared q → ∀ h, own.bytes h q) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 → ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        ∀ z al, a.outside = .system (.gives z al) → (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
          ∀ p, Fitting E (own.bytes h) own.errno v p (z.of v) al → (∀ q, Claim.bytes p (max 1 (z.of v)) q → ¬ spared q) → ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p := by
  obtain ⟨own, e, w, l, g, _, quiet, holds, stays, returns⟩ := own_gives_kept' H models base start spared E s sound fair placed safe code bound distinct tidy err
  refine ⟨own, e, w, l, g, stays, quiet, holds, ?_⟩
  intro k a x pick there how h v owed owes z al eq
  have give := returns k a x pick there how h v (.of_blocks (.inl (by rw [eq]; rfl))) owed owes _ eq
  exact ⟨by have some := give.2.1; split <;> first | trivial | exact some ‹_›, fun p f away => give.2.2 p (.inr ⟨f, away⟩)⟩

/-- The same witness records each successful malloc or calloc as a new block. -/
theorem own_gives_new : ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  Bounded H start → H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 → ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (∀ z al, a.outside = .system (.gives z al) → (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
          ∀ p, Fitting E (own.bytes h) own.errno v p (z.of v) al → ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p ∧
            ∃ m, own.New (⟨k, v, t, r⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) m al) ∧
        (∀ r z al, a.outside = .system (.moves r z al) → (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
          ∀ p, Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) al → ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = p) := by
  intro H models base start E s sound fair placed safe code bound distinct tidy err
  obtain ⟨own, e, w, l, g, fixed, quiet, holds, returns⟩ :=
    own_gives' H models base start E s sound fair placed safe code bound distinct tidy err
  refine ⟨own, e, w, l, g, fixed, quiet, holds, ?_⟩
  intro k a x pick there how h v owed owes
  have give := fun b (eq : a.outside = .system b) (deals : a.outside.allocates = true) => returns k a x pick there how h v (.of_blocks (.inl deals)) owed owes b eq
  constructor
  · intro z al eq
    obtain ⟨go, null, fit⟩ := give _ eq (by rw [eq]; rfl)
    refine ⟨by split <;> first | trivial | exact null ‹_›, ?_⟩
    intro p f
    obtain ⟨t, r, ret, first⟩ := fit p (.inr f)
    refine ⟨t, r, ret, first, ?_⟩
    have step := go t r ret
    simp only [eq, Own.GoesOn, first] at step
    exact step.resolve_left fun zero => f.some zero.1
  · intro r z al eq
    obtain ⟨_, some, fit⟩ := give _ eq (by rw [eq]; rfl)
    exact ⟨by split <;> first | trivial | exact (some ‹_›).imp fun _ => .imp fun _ y => ⟨y.1, y.2.1⟩, fun p f => fit p (.inr f)⟩


namespace FourBlocks
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- One byte fits in the incoming state of `malloc_can_give`. -/
theorem fitting : Fitting machine (library.bytes []) library.errno alloc.first 4096 1 := by
  have space := fits (L := pool) first_available
  have enough (q) (hit : Claim.bytes 4096 (max 1 1) q) : Claim.bytes 4096 64 q :=
    heap_prefix (by decide) hit
  refine ⟨by decide, by decide, space.aligned, fun q hit => first_available q (enough q hit),
    fun q hit => space.notErrno q (enough q hit), ?_, ?_⟩
  · have writes : ByteBudget machine (state 1) 4096 272 :=
      Platform.Linked.byteBudget (d := input 1) (m := mapping) (bytes := page) (sites := []) (ret := 0)
        0 (first := 4096) (capacity := 4096) (Platform.Linked.Mapping.output_of_pages (by decide +kernel))
        4096 272 (by decide) (by decide) (by decide +kernel) rfl
    have read : ReadOK (state 1) (memory (state 1)) 4096 1 0xA5 :=
      Platform.Linked.readElement (d := input 1) mapping 0 4096 1 0xA5 rfl
        (by decide +kernel) (by decide +kernel)
    refine ⟨⟨⟨read.low, read.normal⟩, ?_⟩, fun i hi => writes.byte i (by omega)⟩
    intro i hi
    change (memory (state 1) _).isSome = true
    rw [read.bytes i hi]
    rfl
  · exact fun q hit => reach.reach q (.inl (first_available q (enough q hit)))

end FourBlocks

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
