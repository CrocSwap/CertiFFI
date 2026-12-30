/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.StoreListAdd
public import CertiFFI.Card.Entry.CallSafety.StoreMap
public import CertiFFI.Card.Entry.CallSafety.Table
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Walk.ByteBudget

/-! What a certificate says about a function, for each form of the `certify` line that is defined here.

The generator writes `Spec` for each function. Acceptance compares it with a definition of this file.
* A function that takes only numbers and returns a number: the kernel must find both equal.
* Any other form: the kernel must accept a proof that `Spec` gives the definition here, for every model, and
  that the definition here asks no more of the caller's data than `Spec` does.
* A form without a definition here is reported as not compared.

`value` is always the model of the author file, applied to what the `certify` line names: registers, and the
contents of arrays and tables. Acceptance fills it in, not the generator. For a function that returns the
address of an element, the model gives the number of the element. The claim is about its address, or 0 for none,
and says that the number lies in the array or, in the form without null, is at most its length (`Search`).

Every definition is about a run without interruption (see `Returns`). Nothing is said about the condition
flags after the return. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The lower `bits` bits of register `x<r>`. The other bits are free: after a function that returns 32 bits,
nothing is known about the upper half of the register. The generator's acceptance and `tools/open_door/check` refuse a
register above x30 in the claims of this library, so the 0 below never counts there. In a statement of your own nobody
checks it. -/
def reg (bits : Nat) (g : Vector (BitVec 64) 31) (r : Nat) : BitVec bits :=
  let word := if h : r < 31 then g[r] else 0
  if h : bits = 64 then h ▸ word else word.extractLsb' 0 bits

/-- An argument: register `x<r>` when the function is called. -/
def arg (bits : Nat) (s : State) (r : Nat) : BitVec bits := reg bits s.regs.gpr r

/-- The memory that the program can read. -/
def memory (s : State) : Bytes := Translate.el0ReadByte? (seeReset s)

/-- The code of one function: its address, its instructions, and the alignment of each access. -/
structure Code where
  pc : BitVec 64
  text : Listing.Text
  width : Nat → Nat

/-- Every function of the list lies in memory at its address. -/
def Loaded (plan : AccessPlan) (E : Env) : List Code → Prop
  | [] => True
  | [f] => Layout.Placed plan E f.pc f.text f.width
  | f :: fs => Layout.Placed plan E f.pc f.text f.width ∧ Loaded plan E fs

/-- The function and all functions that it `reaches` are loaded, the processor is about to run its first
instruction, and `P` follows. `E.Safe`: nobody writes to the code, and the return address is outside. `At` and
`E.Safe` ask for more than that, for example user mode, no pending interrupt and ordinary memory. The section
"What a pass means and assumes" of docs/MATRIX.md lists it. -/
def Called (f : Code) (reaches : List Code) (plan : AccessPlan) (E : Env) (s : State) (P : Prop) : Prop :=
  Loaded plan E (f :: reaches) → E.Safe → CodeDet E.code → At E (Layout.pc f.pc f.text 0) s → P

/-- With the return address in x30, there is a run without interruption that returns to it after `steps`
instructions. Nothing is said about interrupted runs, signals or other threads. The data that it touches lies
in `scope`. `Done` holds then. This says that there is such a run. It does not say that there is no other.
`Run` also says that the lower 128 bits of V0 to V31 are as before (`Run.vector` below). Nothing is said about
the upper bits of the SVE registers. -/
def Returns (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (steps : Nat)
    (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ t, Run E steps s t ∧ Recorded plan E scope steps s t ∧ t.regs._PC = E.ret ∧ Done t

theorem Run.vector {E : Env} {steps : Nat} {s t : State} (run : Run E steps s t) (r : Fin 32) :
    (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128 := run.vec r

/-- Registers from `x<kept>` on are as before. The generator's acceptance and `tools/open_door/check` take no `kept` above
18 in the claims of this library, so there this always includes x18 to x30. In a statement of your own the number may be
larger: `Kept 19` leaves out x18 only. -/
def Kept (kept : Nat) (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), kept ≤ j → g[j] = s.regs.gpr[j]

/-- The function touches no data. It returns `value` in the lower `bits` bits of `x<result>`. The stack
pointer, the memory and the registers from `x<kept>` on are as before. -/
def Scalar (bits : Nat) (f : Code) (reaches : List Code) (kept result : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    Returns plan E s (fun _ => False) (steps s) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s

/-- Like `Scalar`, and no register but `x<result>` changes. -/
def Exact (f : Code) (result : Nat)
    (steps : State → Nat) (value : State → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    Returns plan E s (fun _ => False) (steps s) fun t =>
      atState s (s.regs.gpr.setIfInBounds result (value s)) s.regs.SP_EL0 none (memory s) t

/-- Like `Scalar`, but the caller lends `frame` bytes below the stack pointer. The function touches no other
data. Afterwards these bytes can hold anything, also numbers that the function worked with. The rest of the
memory is as before. -/
def Frame (bits : Nat) (f : Code) (kept result frame : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Returns plan E s (IsaWitness.Release.Export.KitMem.InFootX bottom frame) (steps s) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
        Versions.Effect (memory s) V bottom frame ∧ reg bits g result = value s

/-- Like `Frame`, for a function that calls others and goes on after each call. The code of every function that it
`reaches` must be loaded, too. `frame` counts the bytes below the stack pointer that this function and the functions
below it use together. Afterwards these bytes can hold anything, also numbers that the callees worked with. `steps`
counts the instructions of all of them. The callees do not appear in the result: `value` is the model of this function
alone. -/
def Calls (bits : Nat) (f : Code) (reaches : List Code) (kept result frame : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Returns plan E s (IsaWitness.Release.Export.KitMem.InFootX bottom frame) (steps s) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
        Versions.Effect (memory s) V bottom frame ∧ reg bits g result = value s

/-- `n` bytes from `base` on. -/
def bytes (base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop := ∃ i < n, p = base + BitVec.ofNat 64 i

/-- What the caller must supply for a read-only array: x`ptr` points to the elements `xs`, each of `size`
bytes, aligned and readable, below 2^55. All 64 bits of x`bound` hold the number of elements or, with
`ends`, the address behind the last one. -/
structure Elements (size ptr : Nat) (ends : Bool) (bound : Nat) (s : State) (xs : List (BitVec (size * 8))) :
    Prop where
  count : match ends with
    | true => arg 64 s bound = arg 64 s ptr + BitVec.ofNat 64 (size * xs.length)
    | false => (arg 64 s bound).toNat = xs.length
  low : (arg 64 s ptr).toNat + size * xs.length ≤ 2^55
  aligned : (arg 64 s ptr).toNat % size = 0
  read : ∀ i (hi : i < xs.length),
    ReadOK s (memory s) (arg 64 s ptr + BitVec.ofNat 64 (size * i)) size xs[i]

/-- The function reads the array `xs` and touches no other data. It returns `value` in the lower `bits` bits
of x`result`. The stack pointer, the memory and the registers from x`kept` on are as before. -/
def Array (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound bits kept result : Nat)
    (steps : State → List (BitVec (size * 8)) → Nat)
    (value : State → List (BitVec (size * 8)) → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs : List (BitVec (size * 8)), Elements size ptr ends bound s xs →
    Returns plan E s (bytes (arg 64 s ptr) (size * xs.length)) (steps s xs) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s xs

/-- Like `Returns`, after some number of instructions that is not named here. -/
def Stops (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ steps t, Run E steps s t ∧ Recorded plan E scope steps s t ∧ t.regs._PC = E.ret ∧ Done t

/-- Like `Array` with the number of elements in x`bound`, for a loop that ends when its values say so. The claim
is that it does end. It does not say after how many instructions. -/
def ArrayLoop (size : Nat) (f : Code) (ptr bound kept result : Nat)
    (value : State → List (BitVec (size * 8)) → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs : List (BitVec (size * 8)), Elements size ptr false bound s xs →
    Stops plan E s (bytes (arg 64 s ptr) (size * xs.length)) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧
        (reg 64 g result).toNat = (value s xs).toNat

/-- The same for a loop that takes numbers only. It touches no data. -/
def NumberLoop (f : Code) (kept result : Nat) (value : State → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    Stops plan E s (fun _ => False) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧
        (reg 64 g result).toNat = (value s).toNat

/-- A read-only table: x`reg` points to `count` elements of `size` bytes, at a multiple of `align`. -/
structure Fixed where
  reg : Nat
  size : Nat
  count : Nat
  align : Nat

/-- A value of `bits` bits that depends on the contents of the tables. -/
def Uses (bits : Nat) : List Fixed → Type
  | [] => BitVec bits
  | t :: ts => List (BitVec (t.size * 8)) → Uses bits ts

/-- The bytes of the tables. -/
def reads (s : State) : List Fixed → BitVec 64 → Prop
  | [], _ => False
  | [t], p => bytes (arg 64 s t.reg) (t.size * t.count) p
  | t :: ts, p => bytes (arg 64 s t.reg) (t.size * t.count) p ∨ reads s ts p

/-- Whatever the tables hold, `P` is true for the value of `f` at these contents. The caller must supply that
each table is readable, aligned as stated and below 2^55. Nothing says that a table holds particular values. -/
def ForTables (s : State) (bits : Nat) : (ts : List Fixed) → Uses bits ts → (BitVec bits → Prop) → Prop
  | [], f, P => P f
  | t :: ts, f, P => ∀ xs : List (BitVec (t.size * 8)),
      Table.InputAt s (arg 64 s t.reg) t.size t.count t.align xs → ForTables s bits ts (f xs) P

/-- The function reads the tables and touches no other data. It returns `value` of their contents in the lower
`bits` bits of x`result`.
The stack pointer, the memory and the registers from x`kept` on are as before. -/
def Tables (bits : Nat) (f : Code) (tables : List Fixed) (kept result : Nat) (steps : Nat)
    (value : State → Uses bits tables) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ForTables s bits tables (value s) fun y => Returns plan E s (reads s tables) steps fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = y

/-- A second read-only array with as many elements as the first, `n`. -/
structure Beside (size ptr : Nat) (n : Nat) (s : State) (ys : List (BitVec (size * 8))) : Prop where
  same : n = ys.length
  low : (arg 64 s ptr).toNat + size * n ≤ 2^55
  aligned : (arg 64 s ptr).toNat % size = 0
  read : ∀ i (hi : i < ys.length),
    ReadOK s (memory s) (arg 64 s ptr + BitVec.ofNat 64 (size * i)) size ys[i]

/-- Like `Array`, with a second array. -/
def TwoArrays (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound size' ptr' bits kept result : Nat)
    (steps : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → Nat)
    (value : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs, Elements size ptr ends bound s xs → ∀ ys, Beside size' ptr' xs.length s ys →
    Returns plan E s (fun p => bytes (arg 64 s ptr) (size * xs.length) p ∨ bytes (arg 64 s ptr') (size' * xs.length) p)
      (steps s xs ys) fun t =>
        ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s xs ys

/-- The address of element `i` of the array that x`ptr` points to. -/
def element (size ptr : Nat) (s : State) (i : Nat) : BitVec 64 := arg 64 s ptr + BitVec.ofNat 64 (size * i)

/-- The address of the element that was found, or 0. -/
def found (size ptr : Nat) (s : State) : Option Nat → BitVec 64
  | some i => element size ptr s i
  | none => 0

/-- A position in an array of `n` elements, or `n` itself: one behind the last, for "not found". -/
def upTo (n i : Nat) : Prop := i ≤ n

/-- If there is a position, it is one of the `n` elements. -/
def within (n : Nat) (place : Option Nat) : Prop := ∀ i, place = some i → i < n

/-- Like `Array`, for a function that returns the address of an element. `value` is a position, and x`result` holds
its `address` (`element` or `found`). The position lies in the array: `inside` is `upTo` or `within`. Without this
a wrong position could have the right address, because addresses wrap around at 2^64. -/
def Search {α : Type} (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound kept result : Nat)
    (address : State → α → BitVec 64) (inside : Nat → α → Prop)
    (steps : State → List (BitVec (size * 8)) → Nat)
    (value : State → List (BitVec (size * 8)) → α) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs : List (BitVec (size * 8)), Elements size ptr ends bound s xs →
    Returns plan E s (bytes (arg 64 s ptr) (size * xs.length)) (steps s xs) fun t =>
      (∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧
        reg 64 g result = address s (value s xs)) ∧ inside xs.length (value s xs)

/-- Like `Search`, with a second array. The address may lie in either. -/
def SearchTwo {α : Type} (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound size' ptr' kept result : Nat)
    (address : State → α → BitVec 64) (inside : Nat → α → Prop)
    (steps : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → Nat)
    (value : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → α) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs, Elements size ptr ends bound s xs → ∀ ys, Beside size' ptr' xs.length s ys →
    Returns plan E s (fun p => bytes (arg 64 s ptr) (size * xs.length) p ∨ bytes (arg 64 s ptr') (size' * xs.length) p)
      (steps s xs ys) fun t =>
        (∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧
          reg 64 g result = address s (value s xs ys)) ∧ inside xs.length (value s xs ys)

/-- A field of a record: how many bytes behind its start, and how many bytes long. -/
structure Field where
  offset : Nat
  size : Nat

/-- The contents of a record: its fields in order. -/
def Row : List Field → Type
  | [] => Unit
  | [f] => BitVec (f.size * 8)
  | f :: g :: fs => BitVec (f.size * 8) × Row (g :: fs)

/-- The address of this field in record `i` of the array that x`ptr` points to. -/
def Field.address (f : Field) (size ptr : Nat) (s : State) (i : Nat) : BitVec 64 :=
  match f.offset with
  | 0 => element size ptr s i
  | n + 1 => element size ptr s i + BitVec.ofNat 64 (n + 1)

/-- Each of these fields can be read in every record, and it holds what `get` says. -/
def ReadsFields {α : Type} (size ptr : Nat) (s : State) (xs : List α) : (fs : List Field) → (α → Row fs) → Prop
  | [], _ => True
  | [f], get => ∀ i (hi : i < xs.length), ReadOK s (memory s) (f.address size ptr s i) f.size (get xs[i])
  | f :: g :: fs, get =>
    (∀ i (hi : i < xs.length), ReadOK s (memory s) (f.address size ptr s i) f.size (get xs[i]).1) ∧
      ReadsFields size ptr s xs (g :: fs) fun x => (get x).2

/-- For the proof in acceptance. -/
theorem ReadsFields.cons {α : Type} (size ptr : Nat) (s : State) (xs : List α) (f g : Field) (fs : List Field)
    (get : α → Row (f :: g :: fs))
    (a : ∀ i (hi : i < xs.length), ReadOK s (memory s) (f.address size ptr s i) f.size (get xs[i]).1)
    (b : ReadsFields size ptr s xs (g :: fs) fun x => (get x).2) :
    ReadsFields size ptr s xs (f :: g :: fs) get :=
  ⟨a, b⟩

/-- What the caller must supply for an array of records of `size` bytes with contents `xs`: all 64 bits of
x`bound` hold the number of records, x`ptr` is aligned, the array ends below 2^55, and the fields can be read.
Nothing is asked for bytes between the fields. -/
structure RecordArray (size align : Nat) (fields : List Field) (ptr bound : Nat) (s : State)
    (xs : List (Row fields)) : Prop where
  count : (arg 64 s bound).toNat = xs.length
  low : (arg 64 s ptr).toNat + size * xs.length ≤ 2^55
  aligned : (arg 64 s ptr).toNat % align = 0
  read : ReadsFields size ptr s xs fields fun x => x

/-- Like `Array`, for records. -/
def Records (size align : Nat) (fields : List Field) (f : Code) (ptr bound kept result : Nat)
    (steps : State → List (Row fields) → Nat) (value : State → List (Row fields) → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs, RecordArray size align fields ptr bound s xs →
    Returns plan E s (bytes (arg 64 s ptr) (size * xs.length)) (steps s xs) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg 64 g result = value s xs

/-! ## Functions that write

A certificate holds for every `E` that meets its conditions. `Recorded` says that each byte of each store lies in
`E.writes` (up to the tag of the address). So take the destination for `E.writes`: then no instruction stores
anywhere else. -/

/-- The function returns. The `n` elements from x`ptr` on then are `out`, and every other byte is as before.
With `back`, x`ptr` still holds the address. The stack pointer and the registers from x`kept` on are as before. -/
def Fills (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (size ptr : Nat) (back : Bool)
    (kept n steps : Nat) (out : List (BitVec (size * 8))) : Prop :=
  Returns plan E s scope steps fun t =>
    ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
      match back with
      | true => reg 64 g ptr = arg 64 s ptr ∧ StoreLoop.WordOutput (memory s) V (arg 64 s ptr) size n out
      | false => StoreLoop.WordOutput (memory s) V (arg 64 s ptr) size n out

/-- What the caller must supply for `n` words of 32 bits that the function reads and writes: they hold `xs`,
are aligned, below 2^55, and may be written, one or two at a time. -/
structure FourBytes (n ptr : Nat) (E : Env) (s : State) (xs : List (BitVec (4 * 8))) : Prop where
  count : xs.length = n
  low : (arg 64 s ptr).toNat + 4 * n ≤ 2^55
  aligned : (arg 64 s ptr).toNat % 4 = 0
  old : StoreLoop.Words (memory s) (arg 64 s ptr) 4 xs
  write : ∀ i k : Nat, i + k ≤ 4 * n → (k = 4 ∨ k = 8) → i % 4 = 0 →
    WriteNormalOK E s (arg 64 s ptr + BitVec.ofNat 64 i) k

/-- The function changes `count` words of 32 bits at x`ptr` from `xs` to `value xs`. It touches no other data. -/
def InPlace (count : Nat) (f : Code) (ptr kept steps : Nat)
    (value : List (BitVec (4 * 8)) → List (BitVec (4 * 8))) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs, FourBytes count ptr E s xs →
      Fills plan E s (bytes (arg 64 s ptr) (4 * count)) 4 ptr false kept count steps (value xs)

/-- What the caller must supply for a destination of `n` elements: aligned, below 2^55, and each may be written.
All 64 bits of x`bound` hold `n` or, with `ends`, the address behind the last element. -/
structure Destination (size ptr : Nat) (ends : Bool) (bound : Nat) (E : Env) (s : State) (n : Nat) : Prop where
  count : match ends with
    | true => arg 64 s bound = arg 64 s ptr + BitVec.ofNat 64 (size * n)
    | false => (arg 64 s bound).toNat = n
  low : (arg 64 s ptr).toNat + size * n ≤ 2^55
  aligned : (arg 64 s ptr).toNat % size = 0
  write : ∀ i < n, WriteNormalOK E s (arg 64 s ptr + BitVec.ofNat 64 (size * i)) size

/-- A source: x`reg` points to elements of `size` bytes. With `same` it may also be the destination itself. -/
structure Source where
  reg : Nat
  size : Nat
  same : Bool

/-- What the caller must supply for a source: `n` elements `xs`, aligned, readable, apart from the destination. -/
structure Readable (size ptr n : Nat) (t : Source) (s : State) (xs : List (BitVec (t.size * 8))) : Prop where
  count : xs.length = n
  apart : match t.same with
    | true => StoreLoop.ApartOrSame (arg 64 s ptr) (arg 64 s t.reg) (size * n)
    | false => Versions.Apart (arg 64 s ptr) (size * n) (arg 64 s t.reg) (t.size * n)
  aligned : (arg 64 s t.reg).toNat % t.size = 0
  read : ∀ i < n, ReadOK s (memory s) (arg 64 s t.reg + BitVec.ofNat 64 (t.size * i)) t.size (xs[i]?.getD 0)

/-- Something that depends on the contents of the sources. -/
def Over (α : Type) : List Source → Type
  | [] => α
  | t :: ts => List (BitVec (t.size * 8)) → Over α ts

/-- `P` holds for `a` and `b` at whatever the sources hold. -/
def ForSources {α β : Type} (size ptr n : Nat) (s : State) :
    (ts : List Source) → Over α ts → Over β ts → (α → β → Prop) → Prop
  | [], a, b, P => P a b
  | t :: ts, a, b, P => ∀ xs, Readable size ptr n t s xs → ForSources size ptr n s ts (a xs) (b xs) P

/-- `p` is byte `m` of element `j` of one of these arrays. -/
def among (s : State) (j m : Nat) (p : BitVec 64) : List Source → Prop
  | [] => False
  | [t] => m < t.size ∧ p = arg 64 s t.reg + BitVec.ofNat 64 (t.size * j) + BitVec.ofNat 64 m
  | t :: ts => (m < t.size ∧ p = arg 64 s t.reg + BitVec.ofNat 64 (t.size * j) + BitVec.ofNat 64 m) ∨ among s j m p ts

/-- The bytes of the destination and of the sources. -/
def touched (size ptr n : Nat) (sources : List Source) (s : State) (p : BitVec 64) : Prop :=
  ∃ j < n, ∃ m, among s j m p (⟨ptr, size, false⟩ :: sources)

/-- The function writes `value` into the destination. It depends on the number of elements and on what the
sources hold at the start. The sources lie apart from the destination or, where the `certify` line allows it, are
the destination itself (`Readable`). The function touches the destination and the sources only, and it stores into
the destination only (see the start of this section). -/
def Writes (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound : Nat) (back : Bool) (sources : List Source)
    (kept : Nat) (steps : State → Nat → Over Nat sources)
    (value : State → Nat → Over (List (BitVec (size * 8))) sources) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ n, Destination size ptr ends bound E s n →
      ForSources size ptr n s sources (steps s n) (value s n) fun k out =>
        Fills plan E s (touched size ptr n sources s) size ptr back kept n k out

/-- Like `Writes`, and `value` depends on the old contents of the destination, too. -/
def Updates (size : Nat) (f : Code) (ptr : Nat) (ends : Bool) (bound : Nat) (back : Bool) (sources : List Source)
    (kept : Nat) (steps : State → Nat → List (BitVec (size * 8)) → Over Nat sources)
    (value : State → Nat → List (BitVec (size * 8)) → Over (List (BitVec (size * 8))) sources) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ n, Destination size ptr ends bound E s n →
      ∀ old, old.length = n → StoreLoop.Words (memory s) (arg 64 s ptr) size old →
        ForSources size ptr n s sources (steps s n old) (value s n old) fun k out =>
          Fills plan E s (touched size ptr n sources s) size ptr back kept n k out

/-- For the proof in acceptance: a statement about a number may be shown for the length of a list with it. -/
theorem atLength {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) {P : Nat → Prop} (p : P xs.length) : P n :=
  h ▸ p

/-- What the caller must supply for two arrays of 32-bit words that may overlap in any way. -/
structure Overlapping (ptr src bound : Nat) (E : Env) (s : State) (xs : List (BitVec (4 * 8))) : Prop where
  count : (arg 64 s bound).toNat = xs.length
  low : (arg 64 s ptr).toNat + 4 * xs.length ≤ 2^55
  low' : (arg 64 s src).toNat + 4 * xs.length ≤ 2^55
  aligned : (arg 64 s ptr).toNat % 4 = 0
  aligned' : (arg 64 s src).toNat % 4 = 0
  old : StoreLoop.Words (memory s) (arg 64 s ptr) 4 xs
  present : Versions.Present (memory s) (arg 64 s src) (4 * xs.length)
  read : ∀ i < xs.length, ∃ d, ReadOK s (memory s) (arg 64 s src + BitVec.ofNat 64 (4 * i)) 4 d
  write : ∀ i < xs.length, WriteNormalOK E s (arg 64 s ptr + BitVec.ofNat 64 (4 * i)) 4

/-- The function changes the 32-bit words `xs` at x`ptr` to `value xs ys`. Here `ys` tells for each word of the
source either its number or, if it lies in the destination, its place there (`StoreLoop.selectors`). For example,
if the source starts one word behind the destination, word 0 of the source is word 1 of the destination. -/
def Overlap (f : Code) (ptr src bound kept : Nat) (steps : List (BitVec (4 * 8)) → Nat)
    (value : (xs : List (BitVec (4 * 8))) → List (StoreLoop.Source32 xs.length) → List (BitVec (4 * 8))) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    ∀ xs, Overlapping ptr src bound E s xs →
      Fills plan E s (fun p => ∃ i < xs.length, ∃ j < 4,
          p = arg 64 s ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j ∨
          p = arg 64 s src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)
        4 ptr false kept xs.length (steps xs)
        (value xs (StoreLoop.selectors (memory s) (arg 64 s ptr) (arg 64 s src) xs.length))

/-- The alignment that an instruction needs for its access, in bytes. An instruction without a data
access has 1, and so has an access to one byte. A pair that is stored with a new stack pointer has 16. An
access of a vector register has 1. The machine here allows it at any byte address, because alignment checking is
off, and the record then says nothing about the alignment of that access.
Every instruction of `Listing.Op` is named, so a new one needs a decision here. -/
def align : Listing.Op → Nat
  | .more x => x.align
  | .stpPre _ => 16
  | .ldp x => register x.sf | .ldpPre x => register x.sf | .ldpPost x => register x.sf
  | .stp x => register x.sf | .stpPost x => register x.sf
  | .ldrU x => register x.v | .ldrPost x => register x.v | .ldrReg x => register x.v | .ldur x => register x.v
  | .ldrPre x => register x.v
  | .strU x => register x.v | .strPre x => register x.v | .strPost x => register x.v
  | .strReg x => register x.v | .stur x => register x.v
  | .ldrswU _ | .ldrswReg _ | .ldursw _ | .ldrswPost _ => 4
  | .ldrhU _ | .ldrhPost _ | .ldrhReg _ | .ldrshU _ | .ldrshPost _ | .ldrshReg _ | .ldursh _ | .ldurh _ | .strhU _ | .strhReg _
  | .sturh _ | .ldrhPre _ | .strhPre _ | .strhPost _
      => 2
  -- Vector registers. All but `.plain` have an access.
  | .ldpV _ | .ldpVPost _ | .stpV _ | .ldrVPost _ | .strVPost _ | .strVReg _
  | .vec _ | .plain _ => 1
  -- One byte.
  | .ldrbU _ | .strbU _ | .ldrbPost _ | .strbPost _ | .ldrbReg _ | .ldrsbReg _ | .strbReg _ | .ldrsbU _
  | .ldursb _ | .ldurb _ | .ldrsbPost _ | .sturb _ | .ldrbPre _ | .strbPre _ => 1
  -- No access to data.
  | .orn _ | .bic _ | .andShift _ | .orr _ | .subShift _ | .subsShift _ | .addShift _ | .ubfm _ | .andsImm _
  | .andImm _ | .ret _ | .condBranch _ | .addImm _ | .subsImm _ | .subImm _ | .movz _ | .bl _ | .jump _
  | .adrp _ | .csinc _ | .cbz _ | .cbnz _ | .tbz _ | .tbnz _ | .mrs _ | .addsShift _ | .addsImm _ | .adc _
  | .adcs _ | .sbc _ | .sbcs _ | .madd _ | .umulh _ | .sbfm _ | .bfm _ | .extr _ | .csel _ | .csinv _ | .csneg _
  | .eorShift _ | .eorImm _ | .orrImm _ | .andsShift _ | .bicsShift _ | .rev _ | .rbit _ | .rev16 _ | .lslv _ | .lsrv _
  | .asrv _ | .rorv _ | .movk _ | .movn _ | .msr _ | .msrImm _ | .sb | .addExtend _ | .subExtend _ | .subsExtend _
  | .udiv _ | .sdiv _ | .clz _ | .smulh _ | .eonShift _
  | .addsExtend _ | .umaddl _ | .smaddl _ | .msub _ | .ccmpReg _ | .ccmpImm _ | .ccmnImm _ | .adr _ | .nop
  | .paciasp | .autiasp | .bti _
  | .br _ | .blr _ => 1
where
  /-- The size bit of the instruction: registers of 64 bits when it is 1, of 32 bits when it is 0. -/
  register (large : BitVec 1) : Nat := if large = 1 then 8 else 4

/-- Every instruction has the alignment above. -/
def Code.aligned (f : Code) : Bool :=
  (List.range f.text.count).all fun i => f.width i == align (f.text.op i)

/-- The same, but `LDR` of a 64-bit register at a fixed offset may also have alignment 1. The certificate then
says nothing about the alignment of that access. Only a function with tables may have it, because a table may
start at any byte. What the caller must supply is `Fixed.align`. -/
def Code.alignedTables (f : Code) : Bool :=
  (List.range f.text.count).all fun i => f.width i == align (f.text.op i) ||
    f.width i == 1 && match f.text.op i with
      | .ldrU _ => align (f.text.op i) == 8
      | _ => false

end CertiFFI.Card.Entry.CallSafety.Claim
end
