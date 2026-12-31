/- SPDX-License-Identifier: Apache-2.0 -/

/-! Five sentences on the calls of a described function, as formulas: what it reads is there (`S1`), what it writes is
there (`S2`), the text at x2 is this one (`S3`), what it takes back was handed out before (`S4`), and what it writes lies
outside the blocks that it takes back (`S5`). Each has a right and a wrong example. Definitions and small lemmas only:
which of them follow from a proof for `check --joint` stands in `SaidListed`. -/
namespace CertiFFI.Card.Entry.CallSafety.Said

-- Lean's implicit Init only. Arithmetic on counts and sizes is unbounded.
abbrev Reg := Fin 31
abbrev Word := Fin (2^64)
abbrev Byte := Fin 256
def space : Nat := 2^64

-- One entry snapshot. The memory image has values even where access is forbidden.
structure Image where
  x : Reg → Word
  sp : Word
  mem : Word → Byte

-- Serial identifies the allocation even when an address has been reused.
structure Block where
  serial : Nat
  start : Word
  size : Nat

-- History is relative to this invocation of the checked function. Handed means
-- handed over on entry, grown means issued earlier by grow in this invocation.
-- Permitted records the description's authority, independently of actual frees.
structure Ledger where
  live : Block → Prop := fun _ => False
  handed : Block → Prop := fun _ => False
  grown : Block → Prop := fun _ => False
  permitted : Block → Prop := fun _ => False

-- Permissions at that very call. No assumption about the contents of output bytes.
structure Call extends Image where
  readable : Word → Prop
  writable : Word → Prop
  ledger : Ledger := {}

-- A collection is a predicate, allowing infinitely many calls and runs.
abbrev Calls := Call → Prop
def only (c : Call) : Calls := fun t => t = c

-- The default choices give the main reading. Switches give alternate formulas.
structure Reading where
  lookups : Bool := true
  guardFieldBase : Bool := false
  modular : Bool := false
  whole : Bool := false
  roundLast : Bool := false
  includeEnd : Bool := false
  requireReadOnWrite : Bool := false

-- A natural byte position is checked before it is projected to a machine address.
def addr (a : Nat) : Word := ⟨a % space, Nat.mod_lt _ (by decide)⟩
def fits (r : Reading) (a : Nat) : Prop := r.modular = true ∨ a < space

-- Load consecutive bytes with the first byte least significant.
def number (s : Image) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (s.mem (addr a)).val + 256 * number s (a+1) n

-- A value, its arithmetic side conditions, and every byte needed to find it.
structure Value where
  n : Nat
  ok : Prop := True
  source : Nat → Prop := fun _ => False

-- Offsets may be negative. Even in the linear reading we keep a total value.
def shift (r : Reading) (v : Value) (k : Int) : Value :=
  let t := (v.n : Int) + k
  ⟨(t % (space : Int)).toNat, v.ok ∧ (r.modular = true ∨ (0 ≤ t ∧ t < space)), v.source⟩

-- Use a computed address as the start of a number of arbitrary byte width.
def loadAt (s : Image) (v : Value) (w : Nat) : Value :=
  ⟨number s v.n w, v.ok, fun a => v.source a ∨ (v.n ≤ a ∧ a < v.n + w)⟩

-- Nested places. Use indexed only for fixed lengths, and literal for globals.
inductive Place where
  | reg (i : Reg)
  | stack (minus : Nat)
  | offset (base : Place) (delta : Int)
  | deref (base : Place) (off : Nat := 0)
  | indexed (base field : Place) (off width : Nat)
  | literal (a : Word)

-- All register and pointer occurrences refer to the same entry image.
def place (r : Reading) (s : Image) : Place → Value
  | .reg i => { n := (s.x i).val }
  | .stack k => shift r { n := s.sp.val } (-(k : Int))
  | .offset p k => shift r (place r s p) k
  | .deref p k => loadAt s (shift r (place r s p) k) 8
  | .indexed p q k w =>
    let u := shift r (place r s p) (loadAt s (shift r (place r s q) k) w).n
    let v := loadAt s (shift r (place r s q) k) w
    ⟨u.n, u.ok ∧ v.ok, fun a => u.source a ∨ v.source a⟩
  | .literal a => { n := a.val }

-- Interpret exactly the specified low bits, including two's complement sign.
def integer (n bits : Nat) (signed : Bool) : Int :=
  let m := 2^bits
  let t := n % m
  if signed && decide (2*t ≥ m) then (t : Int) - m else t

-- Divide with floor, then multiply. The alternative floors the whole expression.
structure Scale where
  add : Int
  divisor : Nat
  factor : Nat
  signed : Bool

def scaled (r : Reading) (f : Scale) (v : Value) (bits : Nat) : Value :=
  let t := integer v.n bits f.signed + f.add
  let q := if r.roundLast then t * f.factor / f.divisor else t / f.divisor * f.factor
  ⟨q.toNat, v.ok ∧ 0 < f.divisor, v.source⟩

-- The same bounds can limit a search or give the exact count without a search.
inductive Bound where
  | reg (i : Reg)
  | diff (hi lo : Reg)

def bound (s : Image) : Bound → Nat
  | .reg i => (s.x i).val
  | .diff i j => (s.x i).val - (s.x j).val

-- Predicates on offsets express all masks. Predicates on numbers express stop sets.
abbrev Mask := Nat → Prop
def allBytes : Mask := fun _ => True
def noBytes : Mask := fun _ => False
def intervals (rs : List (Nat × Nat)) : Mask :=
  fun i => ∃ p ∈ rs, p.1 ≤ i ∧ i ≤ p.2

-- The last four constructors are for reads. A shared count identifies its
-- companion by the companion's place, element width and end register.
inductive Count where
  | fixed (n : Nat)
  | exact (b : Bound)
  | affine (constant : Nat) (terms : List (Nat × Reg))
  | shared (other : Place) (width : Nat) (endReg : Reg)
  | low (i : Reg) (bits : Nat) (f : Scale)
  | fieldOrZero (p : Place) (off width : Nat)
  | scaledField (p : Place) (off width : Nat) (f : Scale)
  | search (stop : Nat → Prop) (limit : Option Bound)
  | untilAddr (endReg : Reg)

-- Access modes state what the description allows, without asserting grow obeys it.
inductive Mode where
  | read | change | write
  deriving DecidableEq

-- A piece names either selected bytes or a sequence of entire elements.
inductive Piece where
  | bytes (mode : Mode) (base : Place) (size : Nat)
      (named : Mask := allBytes) (optional : Bool := false)
  | array (mode : Mode) (base : Place) (width : Nat) (count : Count)

-- One printed description may give many pieces. Keep even repeated entries.
abbrev Description := List Piece

-- A plan separates finding a piece from accessing its named bytes.
structure Plan where
  mode : Mode
  ok : Prop
  source : Nat → Prop
  body : Nat → Prop

-- The register normally points just past the array. Require a whole number
-- of elements. A zero stride cannot determine a count from two addresses.
def toEnd (r : Reading) (s : Image) (v : Value) (z : Nat) (i : Reg) : Value :=
  let e := (s.x i).val
  let d := if r.modular then (e + space - v.n) % space else e - v.n
  ⟨d / z + (if r.includeEnd then 1 else 0),
   v.ok ∧ (r.modular = true ∨ v.n ≤ e) ∧ 0 < z ∧ d % z = 0, v.source⟩

-- Numeric counts. Search is handled separately below, including failure to stop.
def quantity (r : Reading) (s : Image) (d : Description) (v : Value) (z : Nat) :
    Count → Value
  | .fixed n => { n := n }
  | .exact b => { n := bound s b }
  | .affine k terms =>
    { n := terms.foldl (fun n p => n + p.1 * (s.x p.2).val) k }
  | .shared p w i =>
    let t := toEnd r s (place r s p) w i
    { t with ok := t.ok ∧ Piece.array .read p w (.untilAddr i) ∈ d }
  | .low i bits f => scaled r f { n := (s.x i).val } bits
  | .fieldOrZero p k w =>
    let base := place r s p
    if r.guardFieldBase then
      if base.n = 0 then { base with n := 0 } else loadAt s (shift r base k) w
    else if v.n = 0 then { n := 0 } else loadAt s (shift r base k) w
  | .scaledField p k w f => scaled r f (loadAt s (shift r (place r s p) k) w) (8*w)
  | .untilAddr i => toEnd r s v z i
  | .search .. => { n := 0, ok := False }

-- A bounded search can exhaust its bound. An unbounded one must find a hit.
-- Only a strictly earlier hit excuses an element, so the hit itself is included.
def scan (s : Image) (m : Mode) (v : Value) (z : Nat)
    (stop : Nat → Prop) (lim : Option Bound) : Plan :=
  let hit := fun i => stop (number s (v.n + i*z) z)
  let within := fun i => ∀ b, lim = some b → i < bound s b
  ⟨m, v.ok ∧ (lim = none → ∃ i, hit i), v.source,
    fun a => ∃ i, within i ∧ (∀ j, j < i → ¬ hit j) ∧
      v.n + i*z ≤ a ∧ a < v.n + i*z + z⟩

-- Compute the requested byte set before consulting any permission bits.
def plan (r : Reading) (s : Image) (d : Description) : Piece → Plan
  | .bytes m p n named opt =>
    let v := place r s p
    ⟨m, v.ok, v.source, fun a => (opt = true → v.n ≠ 0) ∧
      v.n ≤ a ∧ a < v.n+n ∧ (r.whole = true ∨ named (a-v.n))⟩
  | .array m p z (.search stop lim) => scan s m (place r s p) z stop lim
  | .array m p z k =>
    let v := place r s p
    let q := quantity r s d v z k
    ⟨m, v.ok ∧ q.ok, fun a => v.source a ∨ q.source a,
      fun a => v.n ≤ a ∧ a < v.n + z*q.n⟩

-- "There" for a read means readable. Writing alone makes no old-value claim.
def access (r : Reading) (c : Call) (m : Mode) (a : Word) : Prop :=
  ((m ≠ .write ∨ r.requireReadOnWrite = true) → c.readable a) ∧
  (m ≠ .read → c.writable a)

-- No failed lookup or ill-defined length may silently discard a piece.
def available (r : Reading) (c : Call) (t : Plan) : Prop :=
  t.ok ∧ (r.lookups = true → ∀ a, t.source a → fits r a ∧ c.readable (addr a)) ∧
  ∀ a, t.body a → fits r a ∧ access r c t.mode (addr a)

def memoryClaim (r : Reading) (calls : Calls) (d : Description) : Prop :=
  ∀ c, calls c → ∀ p ∈ d, available r c (plan r c.toImage d p)

-- THE DESCRIPTION of grow: it reads elements of 1 byte at [x0], the 8-byte number at x0 + 8, or 0 if that pointer is NULL. xN is the register at the call of grow, not at the start of the checked function. The proof has shown at each call that this memory is there.
def S1 (calls : Calls) (d : Description) : Prop := memoryClaim {} calls d

-- Alternatives apply singly or in combination, for example payload alone.
def S1_as (r : Reading) (calls : Calls) (d : Description) : Prop := memoryClaim r calls d
def S1_payload := S1_as { lookups := false }

-- Remove read access at just one address, leaving every other byte accessible.
def readHole (s : Image) (a : Nat) : Call :=
  ⟨s, fun b => b ≠ addr a, fun b => b ≠ addr a, {}⟩

-- Any named byte of any piece, including a stop byte, or any byte
-- used to find it. The constructor preserves all pointer, length and data bits.
theorem S1_wrong (s : Image) (d : Description) (p : Piece) (hp : p ∈ d) (a : Nat)
    (h : (plan {} s d p).source a ∨
      (plan {} s d p).body a) :
    ¬ S1 (only (readHole s a)) d := by
  intro good
  have g : available {} (readHole s a) (plan {} s d p) := good _ rfl p hp
  cases h with
  | inl u => exact (g.2.1 rfl a u).2 rfl
  | inr u =>
    have both := (g.2.2 a u).2
    by_cases e : (plan {} s d p).mode = .write
    · exact both.2 (by rw [e]; decide) rfl
    · exact both.1 (Or.inl e) rfl

-- Even perfect permissions do not rescue a missing unbounded sentinel.
theorem S1_noStop (c : Call) (d : Description) (p : Place) (z : Nat) (stop : Nat → Prop)
    (hp : Piece.array .read p z (.search stop none) ∈ d)
    (miss : ∀ i, ¬ stop (number c.toImage ((place {} c.toImage p).n + i*z) z)) :
    ¬ S1 (only c) d := by
  intro good
  obtain ⟨i, hit⟩ := (good c rfl _ hp).1.2 rfl
  exact miss i hit

-- A box at 16 points at 64 and has length three. Its text is A B C.
def boxImage : Image :=
  ⟨fun i => if i.val = 0 then 16 else 0, 1024,
   fun a => match a.val with
    | 16 => 64 | 24 => 3 | 64 => 65 | 65 => 66 | 66 => 67 | _ => 0⟩

def boxCall : Call := ⟨boxImage, fun _ => True, fun _ => True, {}⟩
def textPiece := Piece.array .read (.deref (.reg 0) 0) 1 (.fieldOrZero (.reg 0) 8 8)

theorem S1_right : S1 (only boxCall) [textPiece] := by
  intro c hc p hp
  change c = boxCall at hc
  subst c
  have e := List.mem_singleton.mp hp
  subst p
  refine ⟨?_, ?_, ?_⟩
  · change (True ∧ (false = true ∨ (0 ≤ (16 : Int) ∧ (16 : Int) < space))) ∧
      (True ∧ (false = true ∨ (0 ≤ (24 : Int) ∧ (24 : Int) < space)))
    decide
  · intro _ a ha
    change ((False ∨ (16 ≤ a ∧ a < 24)) ∨ (False ∨ (24 ≤ a ∧ a < 32))) at ha
    simp only [false_or] at ha
    exact ⟨Or.inr (by unfold space; rcases ha with h | h <;> omega), trivial⟩
  · intro a ha
    change 64 ≤ a ∧ a < 67 at ha
    exact ⟨Or.inr (by unfold space; omega), fun _ => trivial, fun _ => trivial⟩

-- Only the final C is inaccessible. The box and the first two bytes still read.
example : ¬ S1 (only (readHole boxImage 66)) [textPiece] := by
  apply S1_wrong boxImage [textPiece] textPiece (by simp) 66
  right
  change 64 ≤ (66 : Nat) ∧ 66 < (67 : Nat)
  decide

-- THE DESCRIPTION of grow: it reads and may change 24 bytes at x0. xN is the register at the call of grow, not at the start of the checked function. The proof has shown at each call that this memory is there and may be written.
def S2 (calls : Calls) (d : Description) : Prop := memoryClaim {} calls d

-- S1 and S2 share the same grammar and follow the mode of each individual piece.
def S2_as (r : Reading) (calls : Calls) (d : Description) : Prop := memoryClaim r calls d
def S2_readableOutput := S2_as { requireReadOnWrite := true }

-- The single exceptional byte is still readable and has exactly the old value.
def writeHole (s : Image) (a : Nat) : Call :=
  ⟨s, fun _ => True, fun b => b ≠ addr a, {}⟩

theorem S2_wrong (s : Image) (d : Description) (p : Piece) (hp : p ∈ d) (a : Nat)
    (m : (plan {} s d p).mode ≠ .read) (h : (plan {} s d p).body a) :
    ¬ S2 (only (writeHole s a)) d := by
  intro good
  exact ((good _ rfl p hp).2.2 a h).2.2 m rfl

-- For read pieces and lookup bytes in a mixed S2 the same read hole works.
theorem S2_missing (s : Image) (d : Description) (p : Piece) (hp : p ∈ d) (a : Nat)
    (h : (plan {} s d p).source a ∨ (plan {} s d p).body a) :
    ¬ S2 (only (readHole s a)) d := S1_wrong s d p hp a h

def boxPiece := Piece.bytes .change (.reg 0) 24 allBytes false

theorem S2_right : S2 (only boxCall) [boxPiece] := by
  intro c hc p hp
  change c = boxCall at hc
  subst c
  have e := List.mem_singleton.mp hp
  subst p
  refine ⟨trivial, fun _ _ h => False.elim h, ?_⟩
  intro a ha
  have h : a < 40 := ha.2.2.1
  exact ⟨Or.inr (by unfold space; omega), fun _ => trivial, fun _ => trivial⟩

-- One text byte at a linear offset from x2, including its read permission.
def textByte (r : Reading) (c : Call) (i : Nat) (b : Byte) : Prop :=
  let a := (c.x 2).val + i
  fits r a ∧ c.readable (addr a) ∧ c.mem (addr a) = b

-- Text is supplied without the final zero. The length-based reading omits
-- the terminator and can include zero in the specified byte sequence.
def textClaim (r : Reading) (cString : Bool) (calls : Calls) (t : List Byte) : Prop :=
  ∀ c, calls c →
    (∀ i (h : i < t.length), (cString = true → t[i] ≠ 0) ∧ textByte r c i t[i]) ∧
    (cString = true → textByte r c t.length 0)

-- THE DESCRIPTION of print_line is for ONE format, '%d\n'. The proof has shown that x2 points to exactly this text at each call.
def S3 (calls : Calls) (t : List Byte) : Prop := textClaim {} true calls t
def S3_bytes := textClaim {} false

-- The whole advertised prefix is present for a fitting text, followed by !
-- instead of the terminator. Even an empty text must have its terminator.
def extraChar (t : List Byte) : Call :=
  { boxCall with toImage :=
    { boxImage with x := fun _ => 32, mem := fun a =>
      if 32 ≤ a.val ∧ a.val - 32 < t.length then t[a.val - 32]?.getD 0 else 33 } }

theorem S3_wrong (t : List Byte) : ¬ S3 (only (extraChar t)) t := by
  intro good
  have h := (good _ rfl).2 rfl
  have fit : 32 + t.length < space := h.1.resolve_left (by decide)
  have e : (addr (32 + t.length)).val = 32 + t.length := Nat.mod_eq_of_lt fit
  have eq := h.2.2
  change (if 32 ≤ (addr (32 + t.length)).val ∧ (addr (32 + t.length)).val - 32 < t.length
    then t[(addr (32 + t.length)).val - 32]?.getD 0 else (33 : Byte)) = 0 at eq
  rw [e, ite_eq_right (by omega)] at eq
  exact (by decide : (33 : Byte) ≠ 0) eq

-- x2 addresses the four bytes 37, 100, 10, 0.
def printCall : Call :=
  { boxCall with toImage :=
    { boxImage with x := fun _ => 32, mem := fun a =>
      match a.val with | 32 => 37 | 33 => 100 | 34 => 10 | _ => 0 } }

theorem S3_right : S3 (only printCall) [37, 100, 10] := by
  intro c hc
  change c = printCall at hc
  subst c
  constructor
  · intro i hi
    change i < 3 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with h | h | h <;> subst i <;>
      exact ⟨fun _ => by decide +revert, Or.inr (by decide), trivial, rfl⟩
  · exact fun _ => ⟨Or.inr (by decide), trivial, rfl⟩

-- The take-back list is positional. Even two copies of one place are two slots.
abbrev Slots := List Place
def slot (r : Reading) (s : Image) (ps : Slots) (i : Fin ps.length) : Value :=
  place r s (ps.get i)

-- Reading an address includes any chain of loads used to obtain it.
def resolved (r : Reading) (c : Call) (v : Value) : Prop :=
  v.ok ∧ (r.lookups = true → ∀ a, v.source a → fits r a ∧ c.readable (addr a))

-- Exactly the live blocks at non-null listed starts are candidates.
def candidate (r : Reading) (c : Call) (ps : Slots) (b : Block) : Prop :=
  c.ledger.live b ∧ b.start.val ≠ 0 ∧
    ∃ i : Fin ps.length, (slot r c.toImage ps i).n = b.start.val

-- The main reading requires liveness for both origins. The other parsing
-- attaches "still given out" only to the caller's blocks.
def eligible (l : Ledger) (both : Bool) (b : Block) : Prop :=
  (l.live b ∧ l.handed b) ∨ (l.grown b ∧ (both = true → l.live b))

-- Check each occurrence, each distinct pair, and the scope of the permission.
def takeClaim (r : Reading) (both exactPermission : Bool) (calls : Calls) (ps : Slots) : Prop :=
  ∀ c, calls c →
    (∀ i : Fin ps.length, let v := slot r c.toImage ps i
      resolved r c v ∧ (v.n = 0 ∨ ∃ b, b.start.val = v.n ∧ eligible c.ledger both b)) ∧
    (∀ i j : Fin ps.length, (slot r c.toImage ps i).n ≠ 0 →
      (slot r c.toImage ps i).n = (slot r c.toImage ps j).n → i = j) ∧
    (∀ b, (c.ledger.permitted b → candidate r c ps b) ∧
      (exactPermission = true → candidate r c ps b → c.ledger.permitted b))

-- grow MAY TAKE BACK a block whose address stands in [x0] when it is called, and no other block. PROVED for each call of grow: each of these addresses is 0 or the start of a block that is still given out, and that is one of those that the caller of enlarge hands over or was handed out during this call of enlarge by grow. No two that are not 0 are the same.
def S4 (calls : Calls) (ps : Slots) : Prop := takeClaim {} true true calls ps
def S4_looseOrigin := takeClaim {} false true
def S4_upperBound := takeClaim {} true false

-- All memory is accessible. The only live allocation is even at the correct
-- start and permitted by the description, but belongs to someone else.
def foreignCall (s : Image) (b : Block) : Call :=
  ⟨s, fun _ => True, fun _ => True,
    { live := fun t => t = b, permitted := fun t => t = b }⟩

theorem S4_wrong (s : Image) (ps : Slots) (i : Fin ps.length) (size serial : Nat)
    (nz : (slot {} s ps i).n ≠ 0) (fit : (slot {} s ps i).n < space) :
    ¬ S4 (only (foreignCall s ⟨serial, ⟨(slot {} s ps i).n, fit⟩, size⟩)) ps := by
  intro good
  obtain ⟨_, _, h⟩ := ((good _ rfl).1 i).2.resolve_left nz
  exact h.elim (fun u => u.2) (fun u => u.1)

-- Catch aliases of different expressions as well as a duplicated list entry.
theorem S4_duplicate (c : Call) (ps : Slots) (i j : Fin ps.length) (ne : i ≠ j)
    (nz : (slot {} c.toImage ps i).n ≠ 0)
    (same : (slot {} c.toImage ps i).n = (slot {} c.toImage ps j).n) :
    ¬ S4 (only c) ps := fun good => ne ((good _ rfl).2.1 i j nz same)

-- One handed-over block, which grow is expressly permitted to return.
def withBlock (s : Image) (b : Block) : Call :=
  ⟨s, fun _ => True, fun _ => True,
    { live := fun t => t = b, handed := fun t => t = b, permitted := fun t => t = b }⟩

def oldText : Block := ⟨1, 64, 3⟩
def growCall := withBlock boxImage oldText
def slots : Slots := [.deref (.reg 0) 0]

theorem S4_right : S4 (only growCall) slots := by
  intro c hc
  change c = growCall at hc
  subst c
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have e : i = ⟨0, by decide⟩ := Fin.ext (by change i.val = 0; have h : i.val < 1 := i.isLt; omega)
    subst i
    refine ⟨⟨?_, ?_⟩, Or.inr ⟨oldText, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · change True ∧ (false = true ∨ (0 ≤ (16 : Int) ∧ (16 : Int) < space))
      decide
    · intro _ a h
      change False ∨ (16 ≤ a ∧ a < 24) at h
      have ha := (h.resolve_left id).2
      exact ⟨Or.inr (by unfold space; omega), trivial⟩
  · intro i j _ _
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    exact Fin.ext (by omega)
  · intro b
    refine ⟨?_, fun _ h => h.1⟩
    intro h
    change b = oldText at h
    subst b
    exact ⟨rfl, by decide, ⟨⟨0, by decide⟩, rfl⟩⟩

-- A block contains exactly its allocated bytes. Real allocations fit in memory.
def inside (b : Block) (a : Nat) : Prop :=
  b.start.val ≤ a ∧ a < b.start.val + b.size

-- A single shared byte violates disjointness. The alternative forbids only
-- complete containment of a nonempty piece.
def separate (anyByte : Bool) (t : Plan) (b : Block) : Prop :=
  if anyByte then ∀ a, t.body a → ¬ inside b a
  else ¬ ((∃ a, t.body a) ∧ ∀ a, t.body a → inside b a)

-- Use all listed live candidates, even if grow would leave them alone.
-- Finding the regions must work. Permissions on the regions are S1/S2's job.
def separationClaim (anyByte whole : Bool) (calls : Calls) (ps : Slots)
    (d : Description) : Prop :=
  ∀ c, calls c →
    (∀ i : Fin ps.length, resolved {} c (slot {} c.toImage ps i)) ∧
    ∀ p ∈ d, let t := plan { whole := whole } c.toImage d p
      t.mode ≠ .read →
        t.ok ∧ (∀ a, t.source a → a < space ∧ c.readable (addr a)) ∧
        (∀ a, t.body a → a < space) ∧
        ∀ b, candidate {} c ps b → separate anyByte t b

-- PROVED for each call of grow: no block, array or variable that the description lets grow change lies in a block that it may take back.
def S5 (calls : Calls) (ps : Slots) (d : Description) : Prop :=
  separationClaim true false calls ps d
def S5_contained := separationClaim false false
def S5_whole := separationClaim true true

-- Supply a live handed-over block of any size at any listed non-null start.
-- It suffices to catch just one byte, even at the edge of a sparse write
-- or the last element of an array. No restriction on other slots or pieces.
theorem S5_wrong (s : Image) (ps : Slots) (i : Fin ps.length) (b : Block)
    (nz : b.start.val ≠ 0) (atSlot : (slot {} s ps i).n = b.start.val)
    (d : Description) (p : Piece) (hp : p ∈ d) (m : (plan {} s d p).mode ≠ .read)
    (a : Nat) (named : (plan {} s d p).body a)
    (lo : b.start.val ≤ a) (hi : a < b.start.val + b.size) :
    ¬ S5 (only (withBlock s b)) ps d := by
  intro good
  have sep := ((good _ rfl).2 p hp m).2.2.2 b ⟨rfl, nz, i, atSlot⟩
  exact sep a named ⟨lo, hi⟩

-- Grow may write the whole box at 16..39 and return the text at 64..66.
theorem S5_right : S5 (only growCall) slots [boxPiece] := by
  intro c hc
  change c = growCall at hc
  subst c
  constructor
  · exact (fun i => (S4_right _ rfl).1 i |>.1)
  · intro p hp
    have e := List.mem_singleton.mp hp
    subst p
    intro _ _
    refine ⟨trivial, fun _ h => False.elim h, ?_, ?_⟩
    · intro a ha
      have h : a < 40 := ha.2.2.1
      unfold space
      omega
    · intro b hb
      have eq : b = oldText := hb.1
      subst b
      intro a ha overlap
      have h : a < 40 := ha.2.2.1
      have l : 64 ≤ a := overlap.1
      omega

-- Concrete edge attack. A two-byte global starts OUTSIDE the block. Only
-- its last byte is shared. This would pass a test of the start alone.
def edge := Piece.bytes .write (.literal 63) 2 allBytes false
example : ¬ S5 (only growCall) slots [edge] := by
  apply S5_wrong boxImage slots ⟨0, by decide⟩ oldText (by decide) rfl
    [edge] edge (by simp) (by change Mode.write ≠ Mode.read; decide) 64
  · exact ⟨fun h => by contradiction, by decide, by decide, Or.inr trivial⟩
  · decide
  · decide

/- Vacuity. All five hold on no calls. At an actual call S1/S2 demand no
payload for an empty list, zero count or width, an empty mask, a skipped
NULL, or a search capped at zero. A clamped difference or scaled count can
also be zero. Lookup and arithmetic obligations remain. There is no guarantee
about unselected bytes or the former value of write-only output. S3 still
checks a zero for empty text (S3_bytes checks nothing then). S4 can have
only zeros, including repeated zeros, or no slots, so no block is authorized.
With one nonzero slot the pair test adds nothing. S5 says nothing about
overlap if there are no live candidates or no named changeable bytes,
including a read-only description or zero-size blocks. It does not itself
prove ownership, permission to write, or that grow actually frees anything. -/

end CertiFFI.Card.Entry.CallSafety.Said
