/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnAll
import CertiFFI.Card.Entry.CallSafety.JointHeap
/-! `own_gives` supplies one library memory for all system assumptions.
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

/-- In the state `v` a new block for `n` bytes can stand at `p`: it lies in `from_`, it is aligned as C promises, and its bytes can be read and written already. A block for 0 bytes takes one byte. -/
structure Fitting (E : Env) (from_ : BitVec 64 → Prop) (errno : BitVec 64) (v : State) (p : BitVec 64) (n : Nat) : Prop where
  some : p ≠ 0#64
  low : p.toNat + max 1 n ≤ 2^55
  aligned : ∀ a ∈ [1, 2, 4, 8, 16], a ≤ n → p.toNat % a = 0
  outOf : ∀ q, Claim.bytes p (max 1 n) q → from_ q
  notErrno : ∀ q, Claim.bytes p (max 1 n) q → ¬ Claim.bytes errno 4 q
  usable : Usable v p n
  reach : ∀ q, Claim.bytes p n q → CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q

/-- As `OwnExists`, with an allocator that DOES give blocks: wherever a block fits in the library's memory of that moment, a call of malloc, calloc or realloc can come back with it, and it can always come back with NULL. That the block is then given out, and out of the library's memory, follows from `GoesOn` in `Holds`. -/
def OwnGives : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t, own.GoesOn h ⟨k, v, t⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.assumed.map (Assumption.far base own s)) touch k) 0 H.assumed models) ∧
      ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 → ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (∀ z, a.outside = .system (.gives z) → (∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = 0#64) ∧
          ∀ p, Fitting E (own.bytes h) own.errno v p (z.of v) → ∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = p) ∧
        (∀ r z, a.outside = .system (.moves r z) → (∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = 0#64) ∧
          ∀ p, Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) → ∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = p)

namespace Giving
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

variable {H : Header} {start own : Own} {a : Assumption} {v t s : State} {h : History}
variable {k : Nat} {b : Blocks} {base p : BitVec 64} {E : Env} {how : How}
variable {rel : History → State → State → Prop}

def kind (H : Header) (k : Nat) : Outside :=
  match H.assumed[k]? with
  | some a => a.outside
  | none => .quiet

def amount (v : State) : Outside → Nat
  | .system (.gives z) | .system (.moves _ z) => max 1 (z.of v)
  | _ => 0

/- Even an impossible history must leave errno available. -/
open Classical in
def measure (H : Header) (start : Own) : History → Nat
  | [] => 0
  | c :: _ =>
    let m := amount c.first (kind H c.number)
    if ∀ q, Claim.bytes (arg 64 c.back 0) m q → ¬ Claim.bytes start.errno 4 q then m else 0

def initial (start : Own) : Heap := ⟨start.bytes [], start.given []⟩

def owner (H : Header) (start : Own) (comes : History → State → State → Prop) : Own :=
  { (initial start).owner (measure H start) (kind H) start.errno [] comes with whole := start.whole }

def pool (own : Own) (h : History) : Heap := ⟨own.bytes h, own.given h⟩

theorem step (hit : H.assumed[k]? = some a) (eq : a.outside = .system b)
    (ok : (pool (owner H start rel) h).Allowed start.errno ⟨k,v,t⟩
      (amount v (.system b)) (.system b)) :
    (owner H start rel).GoesOn h ⟨k,v,t⟩ a.outside := by
  let c : Call := ⟨k,v,t⟩
  have e : kind H c.number = .system b := by simp [c, kind, hit, eq]
  have use : (pool (owner H start rel) h).Allowed start.errno c
      (measure H start (c :: h)) (kind H c.number) := by
    rw [measure, e]
    simp only [c]
    split
    · exact ok
    · next bad =>
      cases b with
      | none | takes => trivial
      | gives z => exact fun ne => False.elim (bad (ok ne).notErrno)
      | moves r z =>
        simp only [Heap.Allowed] at ok ⊢
        split at ok <;> rename_i cond
        · rw [ite_eq_left cond]; exact ok
        · exact False.elim (bad ok.1.notErrno)
  rw [eq, ← e]
  have go := Heap.goesOn (start := initial start) (kind := kind H) (measure := measure H start)
    (bs := []) (comes := rel) (h := h) (c := c) (errno := start.errno) use
  rw [e] at go ⊢
  have move {L : BitVec 64 → Prop} {G : BitVec 64 → Nat → Prop} {r : BitVec 64} {n m : Nat}
      (new : ((initial start).owner (measure H start) (kind H) start.errno [] rel).New
        (c :: h) L G t r n m) : (owner H start rel).New (c :: h) L G t r n m :=
    ⟨new.some, new.size, new.aligned, new.outOf, new.notErrno, new.bytes, new.given, new.usable⟩
  cases b with
  | none | takes => exact go
  | gives => exact go.imp id fun ⟨m, new⟩ => ⟨m, move new⟩
  | moves => exact go.imp id fun ⟨⟨m, new⟩, copy⟩ => ⟨⟨m, move new⟩, copy⟩

theorem quiet (hit : H.assumed[k]? = some a) (eq : a.outside = .quiet) :
    (owner H start rel).GoesOn h ⟨k, v, t⟩ .quiet := by
  have e : kind H k = .quiet := by simp [kind, hit, eq]
  change (owner H start rel).Same h _
  simp only [Own.Same, owner, Heap.owner, Heap.after.eq_2, e, Heap.next, iff_self, implies_true, and_self]

theorem steady (off : H.allocates = false) : (owner H start rel).Steady := by
  have fixed (h : History) : (initial start).after (measure H start) (kind H) h = initial start := by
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
    (owner H start rel).bytes h q := by
  change ((initial start).after (measure H start) (kind H) h).bytes q
  induction h with
  | nil => exact init
  | cons c h ih =>
    have away : ¬ Claim.bytes (arg 64 c.back 0) (measure H start (c :: h)) q := by
      rw [measure]
      split
      · next no => exact fun x => no q x inE
      · rintro ⟨i, hi, _⟩; omega
    rw [Heap.after]
    cases kind H c.number with
    | quiet => exact ih
    | system b =>
      cases b with
      | none => exact ih
      | takes => rw [Heap.next]; split; exact ih; exact Or.inl ih
      | gives => rw [Heap.next]; split; exact ih; exact ⟨ih, away⟩
      | moves => rw [Heap.next]; split; exact ih; exact ⟨Or.inl ih, away⟩

theorem noNull (tidy : start.Tidy []) (m : Nat) : ¬ (owner H start rel).given h 0 m := by
  change ¬ ((initial start).after (measure H start) (kind H) h).given 0 m
  induction h with
  | nil => exact fun x => (tidy.pos 0 m x).1 rfl
  | cons c h ih =>
    rw [Heap.after]
    cases kind H c.number with
    | quiet => exact ih
    | system b =>
      cases b with
      | none => exact ih
      | takes => rw [Heap.next]; split; exact ih; exact fun x => ih x.1
      | gives =>
        rw [Heap.next]; split
        · exact ih
        · next ne => exact fun x => x.elim ih fun y => ne y.1.symm
      | moves =>
        rw [Heap.next]; split
        · exact ih
        · next ne => exact fun x => x.elim (fun y => ih y.1) fun y => ne y.1.symm

abbrev empty : History → State → State → Prop := fun _ _ _ => False

theorem contract (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64)
    (H : Header) (start : Own) (rel : History → State → State → Prop) (h : History) :
    a.contract x us base (owner H start rel) h = a.contract x us base (owner H start empty) h := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d => cases o with | quiet => rfl | system b => cases b <;> rfl

theorem transfer {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat}
    (eq : a.outside = .system b)
    (kept : Kept a.outside signs how c E room v t (owner H start empty) h) :
    Kept a.outside signs how c E room v t (owner H start rel) h := by
  rw [eq] at kept ⊢
  have move : BackSystem c E room v t (owner H start empty) h (.system b) →
      BackSystem c E room v t (owner H start rel) h (.system b) :=
    fun u => ⟨u.stays, u.sp, u.saved, u.float, u.same, u.gives⟩
  cases how with
  | last => exact move kept
  | call | inner => exact ⟨kept.1, move kept.2.1, kept.2.2⟩

/-- Require the return to meet every applicable promise at this program counter. -/
def back (H : Header) (models : Models H.assumed) (base : BitVec 64)
    (start : Own) (E : Env) (s : State) (h : History) (v t : State) : Prop :=
  let own := owner H start empty
  ∀ k a x, Picks H.assumed models k a x → ∀ b, a.outside = .system b →
    v.regs._PC = a.entry.start base s → ∀ how,
    Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧
      (pool own h).Allowed own.errno ⟨k,v,t⟩ (amount v (.system b)) (.system b)

theorem defaultOK (ok : PossibleReturn.ReplyOK v t b) :
    (pool own h).Allowed own.errno ⟨k,v,t⟩ (amount v (.system b)) (.system b) := by
  cases b with
  | none | takes => trivial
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
  | .gives z => Fitting E (own.bytes h) own.errno v p (z.of v)
  | .moves r z => Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q)
      own.errno v p (z.of v)
  | _ => False

def Plan (own : Own) (h : History) (E : Env) (v : State) (k : Nat) (p : BitVec 64)
    (f : Known) : Prop :=
  ∃ W : Bytes, Writable E v W ∧
    (∀ q, Untagged q →
      ¬ ((f.contract own h).Changes v q ∨ own.Taken h v (.system f.blocks) q) →
      W q = memory v q) ∧
    ∀ t : State, arg 64 t 0 = p → (∀ q, Untagged q → memory t q = W q) →
      Walks (seeReset v) (seeReset t) → (f.contract own h).Gives v t ∧
        (pool own h).Allowed own.errno ⟨k,v,t⟩ (amount v (.system f.blocks)) (.system f.blocks)

theorem fits {L : Heap} {e : BitVec 64} {n : Nat}
    (f : Fitting E L.bytes e v p n) (eq : arg 64 t 0 = p) (use : Usable t p n) :
    L.Fits e t n (max 1 n) := by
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

theorem plans (calloc : Offers .calloc) (realloc : Offers .realloc) (f : Known) : Offers f := by
  intro own h E v k p no req
  cases f with
  | malloc => exact malloc req
  | calloc => exact calloc own h E v k p no req
  | realloc => exact realloc own h E v k p no req
  | _ => exact False.elim req

theorem success (offers : ∀ f, Offers f) (H : Header) (a : Assumption) (x : a.says.Model)
    (base : BitVec 64) (how : How) (sound : Assumption.sound H a = true)
    (safe : E.Safe) (sys : a.outside = .system b)
    (no : ∀ m, ¬ own.given h 0 m) (req : Request own h E v p b)
    (o : Owed E s a.entry how (a.entry.start base s) a.room v) :
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
      Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧
      (pool own h).Allowed own.errno ⟨k,v,t⟩ (amount v (.system b)) (.system b) ∧
      arg 64 t 0 = p := by
  obtain ⟨e, room, cs, js, ins, ks, out, says⟩ := a
  change out = .system b at sys
  subst out
  cases says with
  | described d =>
    cases b with
    | none | takes => exact False.elim req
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
    subst b
    obtain ⟨W, writes, allowed, gives⟩ := offers f own h E v k p no req
    let g := v.regs.gpr.set 0 p
    have high : PreservesHigh v g := by
      intro j hj ge
      simp [g, show 0 ≠ j by omega]
    obtain ⟨t, r, _⟩ := PossibleReturn.realize safe o writes high
    have first : t.regs.gpr[0] = p := by rw [r.regs]; simp [g]
    obtain ⟨ok, answer⟩ := gives t first r.mem r.walk
    refine ⟨t, r.returned, .of_quiet _ r.returned r.kernel
      (r.kept_quiet ?_ ?_ H.signs own h room), answer, first⟩
    · exact allowed
    · refine ⟨ok, ?_, vector_control r.fpcr r.enabled H.vectors⟩
      intro j hj lt
      rw [r.regs]
      simp [g, Ne.symm (avoids j hj)]

theorem accepts {models : Models H.assumed} {x : a.says.Model} {P : State → Prop}
    (distinct : H.Distinct base s) (pick : Picks H.assumed models k a x)
    (eq : a.outside = .system b) (there : a.entry.start base s ≠ 0#64)
    (owed : Owed E s a.entry how (a.entry.start base s) a.room v)
    (get : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
      let raw := owner H start empty
      ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
        Kept a.outside H.signs how' (a.contract x H.caller base raw h) E a.room v t raw h ∧
        (pool raw h).Allowed raw.errno ⟨k,v,t⟩ (amount v (.system b)) (.system b) ∧ P t) :
    ∃ t, Returns a.outside E v t (owner H start (back H models base start E s)) h ∧ P t := by
  let raw := owner H start empty
  have sys : a.outside ≠ .quiet := by simp [eq]
  have can : ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
      ((pool raw h).Allowed raw.errno ⟨k,v,t⟩ (amount v (.system b)) (.system b) ∧ P t) ∧
      ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
        Kept a.outside H.signs how' (a.contract x H.caller base raw h) E a.room v t raw h := by
    by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
    · obtain ⟨how', ne, o⟩ := call
      obtain ⟨t, ret, kept, ok⟩ := get how' o
      exact ⟨t, ret, ok, fun _ _ => kept.how sys ne⟩
    · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
        fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
      obtain ⟨t, ret, kept, ok⟩ := get how owed
      exact ⟨t, ret, ok, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
  obtain ⟨t, ret, ⟨ok, goal⟩, kept⟩ := can
  refine ⟨t, ?_, goal⟩
  rw [eq]
  refine ⟨ret, ?_⟩
  intro j a' y other b' eq' pc how' o _
  have e : k = j := PossibleReturn.different distinct pick.get other.get there (owed.pc.symm.trans pc)
  subst j
  cases pick.same other
  have eb := Outside.system.inj (eq.symm.trans eq')
  subst b'
  exact ⟨kept how' o, ok⟩

theorem fill {L : BitVec 64 → Prop} {e : BitVec 64} {n : Nat}
    (f : Fitting E L e v p n)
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
theorem realloc : Offers .realloc := by
  classical
  intro own h E v k p noNull f
  let old := arg 64 v 0
  let n := (Size.reg 1).of v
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
    simp only [Known.blocks, Heap.Allowed, ite_eq_right ne]
    refine ⟨fits (L := L) f eq use, ?_⟩
    intro j given i hi read
    have yes : copy i := ⟨⟨j, given, (Nat.lt_min.mp hi).1⟩, read⟩
    rw [eq, bytes i (Nat.lt_min.mp hi).2]
    exact ite_eq_left yes

def GivesPointer : Blocks → Prop
  | .gives _ | .moves .. => True
  | _ => False

def Provides (H : Header) (models : Models H.assumed) (base : BitVec 64) (own : Own)
    (E : Env) (s : State) : Prop :=
  ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 →
    ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    ∀ b, a.outside = .system b →
      (∀ t, Returns a.outside E v t own h → own.GoesOn h ⟨k,v,t⟩ a.outside) ∧
      (∃ t, Returns a.outside E v t own h ∧ PossibleReturn.ReplyOK v t b) ∧
      ∀ p, (p = 0#64 ∧ GivesPointer b ∨ Request own h E v p b) →
        ∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = p

end Giving

/-- The return guarantee needs fitting only at nonzero addresses.
`Giving.Provides` also records `GoesOn` for every such call, including NULL returns. -/
def OwnGives' : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t, own.GoesOn h ⟨k, v, t⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.assumed.map (Assumption.far base own s)) touch k) 0 H.assumed models) ∧
      Giving.Provides H models base own E s

namespace Giving

theorem together (offers : ∀ f, Offers f) : OwnGives' := by
  intro H models base start E s sound fair _ safe code distinct tidy err
  let rel := back H models base start E s
  let own := owner H start rel
  let raw := owner H start empty
  have returns : Provides H models base own E s := by
    intro k a x pick there how h v owed owes b eq
    have mem := List.mem_of_getElem? pick.get
    rw [show a.contract x H.caller base own h = a.contract x H.caller base raw h from
      contract a x H.caller base H start rel h] at owes
    have fallback : ∃ t, Returns a.outside E v t own h ∧ PossibleReturn.ReplyOK v t b := by
      apply accepts (start := start) (h := h) distinct pick eq there owed
      intro how' o
      obtain ⟨t, ret, kept, ok⟩ := PossibleReturn.one (own := raw) (h := h)
        PossibleReturn.plans H a x base how' mem (sound a mem) (fair.pick pick) safe eq
        (fun i hi => errno (err i hi) ⟨i, hi, rfl⟩) o owes
      exact ⟨t, ret, kept, defaultOK ok, ok⟩
    refine ⟨?_, fallback, ?_⟩
    · intro t ret
      rw [eq] at ret
      have came : rel h v t := ret.2
      exact step pick.get eq (came k a x pick b eq owed.pc how owed owes).2
    · intro p request
      rcases request with ⟨zero, pointer⟩ | req
      · subst p
        obtain ⟨t, ret, ok⟩ := fallback
        refine ⟨t, ret, ?_⟩
        cases b with
        | gives => exact ok
        | moves => exact ok.1
        | none | takes => exact False.elim pointer
      have on : H.allocates = true := by
        refine List.any_eq_true.mpr ⟨a, mem, ?_⟩
        rw [eq]
        cases b with
        | gives | moves => rfl
        | none | takes => exact False.elim req
      apply accepts (start := start) (h := h) distinct pick eq there owed
      intro how' o
      apply success (own := raw) (h := h) offers H a x base how' (sound a mem) safe eq
        (noNull (tidy on)) _ o
      cases b <;> exact req
  refine ⟨own, rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl, fun off => steady off,
    fun _ _ hit eq _ _ _ => quiet hit eq, fun touch => .of_picks _ _ _ ?_, returns⟩
  intro k a x pick sys there
  have mem := List.mem_of_getElem? pick.get
  obtain ⟨b, eq⟩ : ∃ b, a.outside = .system b := by
    cases e : a.outside with
    | quiet => exact absurd e sys
    | system b => exact ⟨b, rfl⟩
  refine ⟨(code a mem sys there).1, (code a mem sys there).2, ?_⟩
  intro how d _ h v _ owed owes _
  obtain ⟨go, ⟨t, ret, _⟩, _⟩ := returns k a x pick there how h v owed owes b eq
  rw [Nat.zero_add]
  refine ⟨⟨⟨t, ret⟩, ?_⟩, go⟩
  intro u r
  rw [eq] at r
  have came : rel h v u := r.2
  have ce : a.contract x H.caller base own h = a.contract x H.caller base raw h :=
    contract a x H.caller base H start rel h
  rw [ce] at owes ⊢
  exact transfer eq (came k a x pick b eq owed.pc how owed owes).1

theorem result (all : OwnGives') : OwnGives := by
  intro H models base start E s sound fair placed safe code distinct tidy err
  obtain ⟨own, e, w, l, g, fixed, quiet, holds, returns⟩ :=
    all H models base start E s sound fair placed safe code distinct tidy err
  refine ⟨own, e, w, l, g, fixed, quiet, holds, ?_⟩
  intro k a x pick there how h v owed owes
  have give := returns k a x pick there how h v owed owes
  constructor
  · intro z eq
    exact ⟨(give _ eq).2.1, fun p f => (give _ eq).2.2 p (.inr f)⟩
  · intro r z eq
    obtain ⟨_, ⟨t, ret, ok⟩, fit⟩ := give _ eq
    exact ⟨⟨t, ret, ok.1⟩, fun p f => fit p (.inr f)⟩

end Giving

theorem own_gives' : OwnGives' := Giving.together (Giving.plans Giving.calloc Giving.realloc)

theorem own_gives : OwnGives := Giving.result own_gives'



/-- The same witness records each successful malloc or calloc as a new block. -/
theorem own_gives_new : ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t, own.GoesOn h ⟨k, v, t⟩ .quiet) ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.assumed.map (Assumption.far base own s)) touch k) 0 H.assumed models) ∧
      ∀ k a x, Picks H.assumed models k a x → a.entry.start base s ≠ 0#64 → ∀ how h v, Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (∀ z, a.outside = .system (.gives z) → (∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = 0#64) ∧
          ∀ p, Fitting E (own.bytes h) own.errno v p (z.of v) → ∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = p ∧
            ∃ m, own.New (⟨k, v, t⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) m) ∧
        (∀ r z, a.outside = .system (.moves r z) → (∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = 0#64) ∧
          ∀ p, Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) → ∃ t, Returns a.outside E v t own h ∧ arg 64 t 0 = p) := by
  intro H models base start E s sound fair placed safe code distinct tidy err
  obtain ⟨own, e, w, l, g, fixed, quiet, holds, returns⟩ :=
    own_gives' H models base start E s sound fair placed safe code distinct tidy err
  refine ⟨own, e, w, l, g, fixed, quiet, holds, ?_⟩
  intro k a x pick there how h v owed owes
  have give := returns k a x pick there how h v owed owes
  constructor
  · intro z eq
    obtain ⟨go, null, fit⟩ := give _ eq
    refine ⟨null, ?_⟩
    intro p f
    obtain ⟨t, ret, first⟩ := fit p (.inr f)
    refine ⟨t, ret, first, ?_⟩
    have step := go t ret
    simp only [eq, Own.GoesOn, first] at step
    exact step.resolve_left fun zero => f.some zero.1
  · intro r z eq
    obtain ⟨_, ⟨t, ret, ok⟩, fit⟩ := give _ eq
    exact ⟨⟨t, ret, ok.1⟩, fun p f => fit p (.inr f)⟩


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
