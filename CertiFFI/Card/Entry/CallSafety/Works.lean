/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.AccessWindow

/-! A claim about one AArch64 function whose arguments are structs, arrays and numbers, and the check of its header.

WHAT A HEADER IS. Not a C header, but the arguments of `Works`: which registers point to what, how long each array is, which values are permitted, which
bits are the result, any further condition (`allowed`), and your model `value`. "The tool" is the program that turns the user's header into these
arguments and accepts the proof; it is not in this file. Example: x0 points to a struct {ptr, len}, and the function returns the sum of `len` bytes at `ptr`.
    def view : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
    def text : ArrayArg := ⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩
    def SumClaim (f : Code) : Prop :=
      Works f [] [view] [text] [] [] false 18 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) none
        fun _ _ ys => (BitVec.ofNat 64 (ys.1.map (·.toNat)).sum, ((), ()), ((), ()))
`view`: at x0 lie 16 bytes, x0 is a multiple of 8, two numbers of 8 bytes at offsets 0 and 8, each value permitted (`[]`), only read, not `or null`, not `loose`.
`text`: elements of 1 byte; the pointer is the number at offset 0 of the struct, their number is the one at offset 8; only read.
Then: it calls nothing; no ranges; no pair in `meet` (none is needed: both areas are only read, so they may overlap); x18 to x30 are
kept; the result is 64 bits of x0; no ranges for results; no further condition; no stack; the number of steps is not named; the model: the sum of the elements `ys.1`, and nothing for the two areas, because they are only read.

WHAT THE CLAIM SAYS. The function is a list of instructions in Lean, run by a formal model of the processor. From every start state in user mode that
meets the header, with the code loaded and every byte of the declared areas already mapped (a new page from malloc often is not, before its first use), some
run that nothing interrupts reaches the return. There the result bits that the header names, the written structs and the written arrays hold what the
model gives. The stack pointer, the registers from x`kept` on (without x18 if `free18`) and all memory outside the written areas and the lent stack are as before.
`Works` alone can be true and say nothing, if no call meets the header. So a function passes only with `Certified`, which also demands:
* `sound`: the header check `Works.headerSound` says `true`. The kernel computes it;
* `satisfiable`: a proof that one ordinary call meets every premise;
* `told`, `shiftsTold`: two lists in the header are the computed ones: result tags of which only the range may be checked, and pointers that are never a multiple of
  their largest alignment. Lean only compares. That the lists come from the user's own words, and are not copied, is the duty of the tool;
* `aligned`, `bounded`, `named`: true alignments (one exception: with a table at any address, `.anywhere`, an 8-byte `LDR` at a fixed offset in the function
  itself, not in one that it calls, may state none, see `alignedFor`), a limit for the stack, and a model that looks only at x0 to x7, the blocks and the arrays. So it may look at a
  register that is no parameter of your function.

WHAT THE HEADER CHECK DEMANDS. First that each part is well formed (sizes, offsets, places, at most x7, or x8 for a `fill` block), that areas counted
from ONE pointer that can meet, one of them written, are declared in `meet`, and that results share no bits. DIFFERENT pointers are not compared: calls where a written area overlaps another area,
undeclared, are not covered, and the check does not warn. Nor does it look at `allowed`: `x0 = 5` there leaves one value of x0.
It also refuses headers that give one register or one piece of memory two meanings, or that ask of one pointer alignments which no address fits: see "The three
rules" below. For each pair that `meet` declares as `.same` it asks this again, as if both pointers were equal. For `.any` it does not: there two equal pointers
may break a range and are then not covered. A pointer that is never aligned is not refused, but the header must say so (`shiftsTold`).

WHAT IT DOES NOT SAY.
* Nothing about calls that break a condition of the header: a struct pointer that is NULL without `or null`, a written area that overlaps another one undeclared, a
  value outside its range, memory that is not mapped yet. An array at NULL with 0 elements IS covered. With more elements, do not rely on it: its bytes
  from address 0 on would have to be mapped. And in this claim a place counted from a NULL pointer, such as `after p 8`, has address 0 too, not 8; so two arrays
  counted from one NULL pointer would both begin at address 0 and overlap.
* Not that your calls meet the conditions, and not that the usual calls do. `satisfiable` shows ONE call. The check refuses known mistakes, not every misleading header.
* Not that the header fits your C or Rust type, nor that the model is what you want.
* Not that your program file holds these instructions. Lean does not know the file: the tool must compare the two.
* Nothing about result bits that the header does not name. With `.void` an error code in x0 is not seen.
* Nothing about interrupts, other threads, time, what memory holds during the call, or what is left in scratch space and in registers below x`kept`.
* With a table at any address: nothing about the alignment of the 8-byte `LDR`s at a fixed offset that state none. The message must name these loads.
The tool must say this in its pass message for the function at hand.

WHAT A TOOL MUST REFUSE for now. `meet` with more than one `.same` entry: the check asks each entry alone, and two that hold at once can leave out calls
that nobody is told about. For the same reason every header for which `easy` (WorksMeet.lean) says `false`: `easy` cannot rule out there that two struct pointers
that may be equal, also pointers loaded from memory, force a written area onto another one. For some of these headers the refusal is stricter than needed. For the
headers that `easy` accepts, the tool must name each pair in `doubtful` in its message. `Certified` asks neither question. And `Chained`, for lists: it has no
header check. This is what a tool must do; it does not say that a tool does it already.

`CertiFFI.Card.Tests.Works.Headers` has headers with the expected answer, among them the example above. The tool for functions that write one struct uses
this claim. Its results are PROVISIONAL, not passes. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-! ## Fields and structs -/
/-- Permitted values, as ranges with both ends included. The empty list permits every value. -/
abbrev Ranges := List (Nat × Nat)
def Ranges.has (rs : Ranges) (n : Nat) : Prop := rs = [] ∨ ∃ r ∈ rs, r.1 ≤ n ∧ n ≤ r.2

/-! ## The result -/
/-- How a result lies in the registers. -/
inductive Answer where
  /-- No result. -/
  | void
  /-- `width` bits of x`reg`, from bit `low` on. -/
  | bits (reg low width : Nat)
  /-- A number of 128 bits, the upper half in x`hi`. -/
  | wide (lo hi : Nat)
  /-- x`reg` holds what x`ptr` held at the call. The model gives nothing for it. -/
  | input (ptr reg : Nat)
  /-- The address of an element of the array at x`ptr`, or the address behind its last element. -/
  | elementAt (size ptr reg : Nat)
  /-- The address of an element of the array at x`ptr`, or 0 for none. -/
  | found (size ptr reg : Nat)
  | both (a b : Answer)
  /-- `width` bits of x`reg`, from bit `low` on, are a tag. A tag in `m`: the result is `a`. A tag in `n`: it is `b`. -/
  | either (reg low width : Nat) (m n : Ranges) (a b : Answer)

def Answer.Value : Answer → Type
  | void => Unit
  | bits _ _ w => BitVec w
  | wide _ _ => BitVec 128
  | input _ _ => Unit
  | elementAt _ _ _ => Nat
  | found _ _ _ => Option Nat
  | both a b => a.Value × b.Value
  | either _ _ _ _ _ a b => a.Value ⊕ b.Value

/-- Bits `low` to `low + w - 1` of a register. Written so that `low = 0` is `reg` itself. -/
def slice (g : Vector (BitVec 64) 31) (r w : Nat) : Nat → BitVec w
  | 0 => reg w g r
  | k + 1 => (reg 64 g r).extractLsb' (k + 1) w

/-- The registers `g` at the return hold `x`. `s` is the state at the call, `n r` the number of elements of the array that x`r`
points to. Nothing is said about bits that are in no part, or about the parts of the case that did not happen. -/
def Answer.Holds (s : State) (g : Vector (BitVec 64) 31) : (r : Answer) → r.Value → (n : Nat → Nat) → Prop
  | void, _, _ => True
  | bits r low w, x, _ => slice g r w low = x
  | wide lo hi, x, _ => BitVec.append (reg 64 g hi) (reg 64 g lo) = (show BitVec (64 + 64) from x)
  | input ptr r, _, _ => reg 64 g r = arg 64 s ptr
  | elementAt size ptr r, (i : Nat), n => i ≤ n ptr ∧ reg 64 g r = element size ptr s i
  | found size ptr r, (i : Option Nat), n => (∀ j, i = some j → j < n ptr) ∧ reg 64 g r = Claim.found size ptr s i
  | both a b, x, n => a.Holds s g x.1 n ∧ b.Holds s g x.2 n
  | either r low w m _ a _, Sum.inl x, n => m.has (slice g r w low).toNat ∧ a.Holds s g x n
  | either r low w _ m _ b, Sum.inr x, n => m.has (slice g r w low).toNat ∧ b.Holds s g x n
termination_by structural r => r

/-! ## Blocks -/
/-- `count` elements of `size` bytes, one after another, from `offset` bytes behind the start of a block. -/
structure Part where (offset size count : Nat) (valid : Ranges)
def Contents : List Part → Type
  | [] => Unit
  | p :: ps => Vector (BitVec (p.size * 8)) p.count × Contents ps
/-- Every value is a permitted one. -/
def Valid : (ps : List Part) → Contents ps → Prop
  | [], _ => True
  | p :: ps, x => (∀ i (hi : i < p.count), p.valid.has x.1[i].toNat) ∧ Valid ps x.2
def Holds (V : Bytes) (base : BitVec 64) : (ps : List Part) → Contents ps → Prop
  | [], _ => True
  | p :: ps, x => (∀ i (hi : i < p.count),
      Versions.wordView V (base + BitVec.ofNat 64 (p.offset + p.size * i)) p.size x.1[i]) ∧ Holds V base ps x.2

/-- The function reads the block, updates it, fills it without knowing its contents, or uses it as scratch space. -/
inductive Use | read | update | fill | scratch  deriving DecidableEq
def Use.writes (u : Use) : Bool := u != .read

/-- The `n`-byte number at `a`. A byte that is not there counts as 0. -/
def number (V : Bytes) (a : BitVec 64) (n : Nat) : BitVec (n * 8) :=
  Versions.pack (fun i => (V (a + BitVec.ofNat 64 i)).getD 0) n
/-- Where memory starts: in x`r`; `n` bytes below the stack pointer; where the pointer `offset` bytes behind another place
points; `n` bytes before or after a place. `.belowSP 0` is the stack pointer itself:
arguments on the stack start there. All of it is read at the call. A place reached from address 0 has address 0. -/
inductive Place | reg (r : Nat) | belowSP (n : Nat) | stored (p : Place) (offset : Nat) | before (p : Place) (n : Nat)
  | after (p : Place) (n : Nat) | plus (p q : Place) (offset size : Nat)
  /-- Bytes after the first instruction, relative to the PC at the call. -/
  | start (d : Nat)
  /-- `d` bytes after the thread register, as it stands at the call: a variable that each thread has for itself. Only the joint claim takes it, see `Header.threadsSound`. -/
  | thread (d : Nat)
  deriving DecidableEq
/-- `a` plus `d`, for `plus`. The sum never wraps: beyond the last address it stays there. No memory is described above 2^55 (`ArrayGiven.low`), so a claim says
nothing about a call with such a sum, and at every other call this is `a + d` (`Place.moved_low`, `Place.moved_eq`). -/
def Place.moved (a : BitVec 64) (d : Nat) : BitVec 64 := BitVec.ofNat 64 (min (a.toNat + d) 0xffffffffffffffff)
def Place.address (s : State) : Place → BitVec 64
  | .start d => s.regs._PC + BitVec.ofNat 64 d
  | .thread d => ArmFull.Register.TPIDR_EL0.get s.regs + BitVec.ofNat 64 d
  | .reg r => arg 64 s r
  | .belowSP n => s.regs.SP_EL0 - BitVec.ofNat 64 n
  | .stored p o => if p.address s = 0 then 0 else number (memory s) (p.address s + BitVec.ofNat 64 o) 8
  | .before p n => if p.address s = 0 then 0 else p.address s - BitVec.ofNat 64 n
  | .after p n => if p.address s = 0 then 0 else p.address s + BitVec.ofNat 64 n
  | .plus p q o z => if p.address s = 0 then 0 else
      Place.moved (p.address s) (if q.address s = 0 then 0 else (number (memory s) (q.address s + BitVec.ofNat 64 o) z).toNat)
/-- No `plus` in it, at any depth. -/
def Place.single : Place → Bool
  | .reg _ | .belowSP _ | .start _ | .thread _ => true
  | .stored p _ | .before p _ | .after p _ => p.single
  | .plus .. => false
/-- The pointer that the place is counted from is 0. `before p 8` for p = 8 also has address 0, but there the pointer is not 0: then
for a block neither the claim's `some` nor its `none` case applies, and the claim says nothing. -/
def Place.absent (s : State) : Place → Prop
  | .before p _ | .after p _ | .plus p _ _ _ => p.absent s
  | p => p.address s = 0

/-- With `null` (the first of the two Bools), the address may be 0 and then there is no block. With `loose` (the second), bytes in no part may change. -/
structure Block where (place : Place) (size align : Nat) (parts : List Part) (use : Use) (null loose : Bool)
def Block.moves (b : Block) : Bool := match b.place with | .start _ => true | _ => false
def Block.base (b : Block) (s : State) : BitVec 64 := b.place.address s

/-- `Option` where the pointer may be 0. -/
def OrNull (null : Bool) (α : Type) : Type := match null with | true => Option α | false => α
def OrNull.option {α : Type} : (null : Bool) → OrNull null α → Option α
  | true, x => x
  | false, x => some x
/-- What the model gives back for a block: contents if it is written, otherwise nothing. -/
def Back (u : Use) (null : Bool) (α : Type) : Type := match u with | .update | .fill => OrNull null α | _ => Unit
def Back.option {α : Type} : (u : Use) → (null : Bool) → Back u null α → Option α
  | .update, n, y | .fill, n, y => OrNull.option n y
  | .read, _, _ | .scratch, _, _ => none

/-- What the caller must supply for a block with contents `x`. For `fill` and `scratch` nothing connects `x` to memory. -/
structure BlockGiven (b : Block) (E : Env) (s : State) (x : Contents b.parts) : Prop where
  some : b.base s ≠ 0
  low : (b.base s).toNat + b.size ≤ 2^55
  aligned : (b.base s).toNat % b.align = 0
  read : b.use = .read ∨ b.use = .update →
    Access.ReadGrant s (b.base s) b.size ∧ Holds (memory s) (b.base s) b.parts x ∧ Valid b.parts x
  write : b.use ≠ .read → Access.WriteGrant E s (b.base s) b.size
/-- Contents before the call. For `fill` and `scratch` the contents are arbitrary; only whether the pointer is 0 means something. -/
def Ins : List Block → Type | [] => Unit | b :: bs => OrNull b.null (Contents b.parts) × Ins bs
/-- Contents after the call. -/
def Outs : List Block → Type | [] => Unit | b :: bs => Back b.use b.null (Contents b.parts) × Outs bs
def All (E : Env) (s : State) : (bs : List Block) → Ins bs → Prop
  | [], _ => True
  | b :: bs, x => (match OrNull.option b.null x.1 with | some y => BlockGiven b E s y | none => b.place.absent s) ∧ All E s bs x.2

/-! ## Areas: the layer that all forms share -/
/-- `size` bytes from `start` on. `written`: the function may change them. -/
structure Area where (written : Bool) (start : BitVec 64) (size : Nat)
/-- One area for each block, in order. A pointer that is 0 gives an area of 0 bytes, so positions never move. -/
def areas (s : State) : (bs : List Block) → Ins bs → List Area
  | [], _ => []
  | b :: bs, x => ⟨b.use.writes, b.base s, if (OrNull.option b.null x.1).isSome then b.size else 0⟩ :: areas s bs x.2
def InAreas (all : List Area) (p : BitVec 64) : Prop := ∃ a ∈ all, bytes a.start a.size p
/-- How two areas may meet that need not lie apart: be one and the same, or overlap in any way. Needed only if one of the two is written.
If BOTH are written, `meet` refuses the pair. "a and b may be equal" then needs two certificates. First: both blocks, not in `meet`; it covers the calls where
they lie apart. Second, for a = b: only the block at a; `allowed` says that both registers are equal; the model gives what the one struct holds at the end; the
register of b stands in no other place. Calls where a and b overlap without being equal are in neither. -/
inductive Meet | same | any  deriving DecidableEq
/-- Any two areas lie apart, unless both are only read or `meet` names the pair by its positions. Two positions, never one
area with itself. -/
def ApartAll (meet : List (Nat × Nat × Meet)) (all : List Area) : Prop :=
  ∀ i j (hi : i < all.length) (hj : j < all.length), i < j →
    (all[i].written = false ∧ all[j].written = false) ∨ Versions.Apart all[i].start all[i].size all[j].start all[j].size ∨
    ((i, j, Meet.same) ∈ meet ∧ all[i].start = all[j].start ∧ all[i].size = all[j].size) ∨ (i, j, Meet.any) ∈ meet
/-- Every byte that is in no written area is as before. -/
def OthersUnchanged (s : State) (all : List Area) (V : Bytes) : Prop :=
  ∀ q, (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → V q = memory s q

/-! ## Contents afterwards -/
def inPart (ps : List Part) (j : Nat) : Prop := ∃ p ∈ ps, p.offset ≤ j ∧ j < p.offset + p.size * p.count
/-- The block holds `y`, and its bytes in no part are as before unless `loose`. -/
def WrittenBlock (s : State) (b : Block) (V : Bytes) (y : Contents b.parts) : Prop :=
  Holds V (b.base s) b.parts y ∧ Valid b.parts y ∧ (b.loose = false → ∀ j < b.size, ¬ inPart b.parts j →
    V (b.base s + BitVec.ofNat 64 j) = memory s (b.base s + BitVec.ofNat 64 j))
/-- Each written block that is there holds what the model gives. For a pointer that is 0 the model must give `none`. -/
def BlocksAfter (s : State) (V : Bytes) : (bs : List Block) → Ins bs → Outs bs → Prop
  | [], _, _ => True
  | b :: bs, x, y => (match OrNull.option b.null x.1, Back.option b.use b.null y.1 with
      | some _, some y => WrittenBlock s b V y
      | some _, none => b.use = .read ∨ b.use = .scratch
      | none, y => y = none) ∧ BlocksAfter s V bs x.2 y.2

/-! ## Arrays with a length from the caller -/
/-- A number that the caller passes: the low `bits` bits of x`r`, or `size` bytes in memory; read with or without a sign. -/
inductive Amount
  | reg (r bits : Nat) (signed : Bool)
  | stored (p : Place) (offset size : Nat) (signed : Bool)
  deriving DecidableEq
def Amount.value (s : State) : Amount → Int
  | .reg r bits signed => let x := arg bits s r; if signed then x.toInt else x.toNat
  | .stored p o size signed =>
      let x := if p.address s = 0 then 0 else number (memory s) (p.address s + BitVec.ofNat 64 o) size
      if signed then x.toInt else x.toNat
/-- `(value + plus) / over * times`, rounded down, and 0 if negative. Computed without wrapping. -/
def Amount.length (s : State) (a : Amount) (plus over times : Nat) : Nat := ((a.value s + plus) / over * times).toNat
/-- The most elements that a text may have: a register, or the difference of two registers, 0 if it is negative. The difference of two addresses counts
bytes, so for `minus` the header check demands elements of 1 byte. -/
inductive Limit | reg (r : Nat) | minus (a b : Nat)  deriving DecidableEq
def Limit.of (s : State) : Limit → Nat
  | .reg r => (arg 64 s r).toNat
  | .minus a b => (arg 64 s a).toNat - (arg 64 s b).toNat
/-- `before` are the elements in front of the end mark. `last` is the end mark itself, or `none` if the limit came first. The one
definition of a text. -/
def EndsAt {w : Nat} (stop : Ranges) (limit : Option Nat) (before : List (BitVec w)) (last : Option (BitVec w)) : Prop :=
  (∀ x ∈ before, ¬ stop.has x.toNat) ∧
  match last, limit with
  | some z, none => stop.has z.toNat
  | some z, some n => stop.has z.toNat ∧ before.length < n
  | none, some n => before.length = n
  | none, none => False

/-- The number of elements: fixed; in x`r`; given by the address behind the last one in x`r`; `fixed` plus factor times x`r` for
each pair in `terms`; or the unsigned `size`-byte number `offset` bytes behind a place.
`computed`: the array has `(a + plus) / over * times` elements, and none if that is negative.
`upTo`: the array ends with the first element in `stop`, which belongs to it, or at the limit if that comes first.
`reg r`, `sum` and the limit `.reg r` count all 64 bits of the register. For a count of 32 bits: `.computed (.reg r 32 signed) 0 1 1`.
A limit has no such form: for `strnlen` with a limit of 32 bits the caller must clear the upper half of the register.
`asMany p r size`: as many elements as the array of `size`-byte elements that starts at x`p` and ends in front of x`r`; the header check demands that
this array is declared with `.endAt r`.
`anywhere n`: `n` numbers of 8 bytes that may start at any address, for loads of 8 bytes at a fixed offset. The elements are the bytes, 8 * n of them; the model
gets the numbers with `words8`. See `alignedFor` for what is then not said.
`given`: the claim says nothing here about the length; an equation in `allowed` would have to fix it. The header check refuses `given`.
An array has no `or null`: at NULL it is covered with 0 elements. With more elements, do not rely on it: its bytes from address 0 on would have to be
mapped. And in this claim a place counted from a NULL pointer, such as `after p 8`, has address 0 too, not 8; so two arrays counted from one NULL pointer would
both begin at address 0 and overlap. -/
inductive Length
  | fixed (n : Nat) | reg (r : Nat) | endAt (r : Nat) | sum (fixed : Nat) (terms : List (Nat × Nat))
  | stored (p : Place) (offset size : Nat)
  | computed (a : Amount) (plus over times : Nat) | upTo (stop : Ranges) (limit : Option Limit) | given
  | asMany (p r size : Nat) | anywhere (n : Nat)
  deriving DecidableEq
structure ArrayArg where (size : Nat) (place : Place) (length : Length) (use : Use)
/-- A table that may start at any address. -/
def ArrayArg.anyAddress (a : ArrayArg) : Bool := match a.length with | .anywhere _ => true | _ => false
/-- The numbers of 8 bytes that the bytes `xs` are, lowest byte first. Their number comes from `xs`, so the model cannot name another one. -/
def words8 (xs : List (BitVec (1 * 8))) : List (BitVec (8 * 8)) :=
  (List.range (xs.length / 8)).map fun i => Versions.pack (fun j => xs.getD (8 * i + j) 0) 8
def Rows : List ArrayArg → Type | [] => Unit | a :: more => List (BitVec (a.size * 8)) × Rows more
def Results : List ArrayArg → Type
  | [] => Unit
  | a :: more => Back a.use false (List (BitVec (a.size * 8))) × Results more
structure ArrayGiven (a : ArrayArg) (E : Env) (s : State) (xs : List (BitVec (a.size * 8))) : Prop where
  count : match a.length with
    | .fixed n => xs.length = n
    | .reg r => (arg 64 s r).toNat = xs.length
    | .endAt r => arg 64 s r = a.place.address s + BitVec.ofNat 64 (a.size * xs.length)
    | .sum k ts => ts.foldl (fun n t => n + t.1 * (arg 64 s t.2).toNat) k = xs.length
    | .stored p o z => (if p.address s = 0 then 0 else (number (memory s) (p.address s + BitVec.ofNat 64 o) z).toNat) = xs.length
    | .computed n p o t => n.length s p o t = xs.length
    | .upTo stop limit => ∃ before last, xs = before ++ last.toList ∧ EndsAt stop (limit.map (·.of s)) before last
    | .given => True
    | .asMany p r z => ((arg 64 s r).toNat - (arg 64 s p).toNat) / z = xs.length
    | .anywhere n => xs.length = 8 * n
  low : (a.place.address s).toNat + a.size * xs.length ≤ 2^55
  aligned : (a.place.address s).toNat % a.size = 0
  read : a.use = .read ∨ a.use = .update → Access.ReadGrant s (a.place.address s) (a.size * xs.length) ∧
    StoreLoop.Words (memory s) (a.place.address s) a.size xs
  write : a.use ≠ .read → Access.WriteGrant E s (a.place.address s) (a.size * xs.length)
def Supply (E : Env) (s : State) : (more : List ArrayArg) → Rows more → Prop
  | [], _ => True
  | a :: more, x => ArrayGiven a E s x.1 ∧ Supply E s more x.2
def arrayAreas (s : State) : (more : List ArrayArg) → Rows more → List Area
  | [], _ => []
  | a :: more, x => ⟨a.use.writes, a.place.address s, a.size * x.1.length⟩ :: arrayAreas s more x.2
def ArraysAfter (s : State) (V : Bytes) : (more : List ArrayArg) → Rows more → Results more → Prop
  | [], _, _ => True
  | a :: more, x, y => (match Back.option a.use false y.1 with
      | some y => y.length = x.1.length ∧ StoreLoop.Words V (a.place.address s) a.size y
      | none => True) ∧ ArraysAfter s V more x.2 y.2
/-- How many elements the array has that x`r` points to. For `Answer`, which names an array by its register. -/
def lengths : (more : List ArrayArg) → Rows more → Nat → Nat
  | [], _, _ => 0
  | a :: more, x, r => if a.place = .reg r then x.1.length else lengths more x.2 r

/-! ## Stack bytes below the stack pointer, x18, steps, numbers in registers -/
def below (s : State) (n : Nat) : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 n
/-- The caller lends the `n` bytes below the stack pointer, a multiple of 16 of at most 2^55. For n = 0 nothing is asked. -/
structure StackGiven (n : Nat) (E : Env) (s : State) : Prop where
  bytes : ByteBudget E s (below s n) n
  room : n ≤ s.regs.SP_EL0.toNat
  low : s.regs.SP_EL0.toNat ≤ 2^55
  aligned : s.regs.SP_EL0.toNat % 16 = 0
/-- `false`: exactly `Claim.Kept`. `true`: the same without x18. -/
def KeptAbi (free18 : Bool) (kept : Nat) (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  match free18 with
  | false => Kept kept s g
  | true => ∀ j (hj : j < 31), kept ≤ j → j ≠ 18 → g[j] = s.regs.gpr[j]
/-- With `some n`, the function returns after `n` instructions. With `none` it returns, and the number is not named. -/
def Ended (steps : Option Nat) (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (Done : State → Prop) : Prop :=
  match steps with | some n => Returns plan E s scope n Done | none => Stops plan E s scope Done
/-- `bits` bits of x`reg`, from bit `low` on, with their permitted values. For numbers that are no length: a register that counts elements has that role already, and
the check refuses a range for it in `inputs`. Write the range of a count into `allowed`, for example `1 ≤ (arg 64 s 1).toNat ∧ (arg 64 s 1).toNat ≤ 100`. -/
structure RegBits where (reg low bits : Nat) (valid : Ranges)
def RegBits.ok (g : Vector (BitVec 64) 31) (w : RegBits) : Prop := w.valid.has ((Claim.reg 64 g w.reg).extractLsb' w.low w.bits).toNat

/-! ## The two claims -/
/-- From every start state that meets the premises there is a run without interruption to the return. At its end the result bits that `answer` names, the written
blocks and the written arrays hold what `value` says, and the stack pointer, the registers from x`kept` on (without x18 if `free18`) and all memory outside
the written areas and the lent stack are as before. `value` is your model of the function. `Called` holds the premises about the machine: the code is loaded,
the processor is in user mode, no interrupt waits. `ReadGrant`, `WriteGrant` and `ByteBudget` say that each byte of the areas and of the stack is mapped now.
This holds for every `E` that meets the premises. Take the written areas, with the stack, for `E.writes`: then no instruction stores anywhere
else, up to the tag of an address. A block that is only read is then not stored into, unless `meet` lets it share bytes with a written one.
Nothing is said about calls that break a premise or `allowed`, about other runs, or about bytes of `scratch` and `loose`.
This alone is not a certificate: see `Certified`.
`kept` is the first register that keeps its value (18: x18 to x30). `inputs` limits bits of argument registers.
The function works on `blocks`, `arrays` and `stack` bytes below the stack pointer, and touches nothing else. Positions for `meet`: 0 is the
stack, then the blocks, then the arrays. `allowed` is a further condition of the header. The header check does not look at it, so the pass message must repeat it. -/
def Works (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    Ended (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-- A list. `start` is the first link target. The next link lies `link` bytes behind a link target. A node begins `back` bytes
before its link target. -/
structure Chain where (start : Place) (link back : Nat)
def Chain.place (c : Chain) : Nat → Place | 0 => c.start | i + 1 => .stored (c.place i) c.link
/-- The list has exactly `n` nodes: `n` links that are not 0, then a 0. -/
def Chain.Ends (c : Chain) (s : State) (n : Nat) : Prop :=
  (∀ i < n, (c.place i).address s ≠ 0) ∧ (c.place n).address s = 0
def Chain.node (c : Chain) (b : Block) (i : Nat) : Block :=
  { b with place := match c.back with | 0 => c.place i | k + 1 => .before (c.place i) (k + 1) }
/-- The register holds the address of node `i`, which must exist, or 0 for `none`. -/
def Points (c : Chain) (b : Block) (s : State) (n : Nat) (r : BitVec 64) : Option Nat → Prop
  | none => r = 0
  | some i => i < n ∧ r = (c.node b i).base s
structure ListResult (answer : Answer) (blocks : List Block) (parts : List Part) where
  (number : answer.Value) (position : Option Nat) (outs : Outs blocks) (nodes : List (Contents parts))
/-- The function works on `blocks` and on the nodes of one list. `node` is the register of a returned node. Without one, the
model may not give a position. -/
def Chained (f : Code) (reaches : List Code) (blocks : List Block) (c : Chain) (b : Block) (inputs : List RegBits)
    (free18 : Bool) (kept : Nat) (answer : Answer) (node : Option Nat) (results : List RegBits)
    (steps : State → Ins blocks → List (Contents b.parts) → Nat)
    (value : State → Ins blocks → List (Contents b.parts) → ListResult answer blocks b.parts) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) →
    ∀ xs, All E s blocks xs → ∀ ns : List (Contents b.parts), c.Ends s ns.length →
    (∀ i (hi : i < ns.length), BlockGiven (c.node b i) E s ns[i]) →
    let all := areas s blocks xs ++ (List.range ns.length).map fun i => (⟨b.use.writes, (c.node b i).base s, b.size⟩ : Area)
    let y := value s xs ns
    ApartAll [] all → Returns plan E s (InAreas all) (steps s xs ns) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧ answer.Holds s g y.number (fun _ => 0) ∧
        (∀ w ∈ results, w.ok g) ∧
        (match node with | some r => Points c b s ns.length (reg 64 g r) y.position | none => y.position = none) ∧
        OthersUnchanged s all V ∧ BlocksAfter s V blocks xs y.outs ∧
        if b.use = .update then y.nodes.length = ns.length ∧
            ∀ i (hi : i < y.nodes.length), WrittenBlock s (c.node b i) V y.nodes[i]
          else y.nodes = []

/-! ## The header check: what the kernel computes; acceptance (the last step of the tool) demands `true`

It refuses known mistakes. It does NOT exclude every empty claim: for that, acceptance demands a proof of `Satisfiable`, below.
Order: the parts one by one; two places that can meet; the table and its three rules; registers and results; the whole check. -/

/-- `ok` holds for every two entries, the earlier one first. -/
def pairwise {α : Type} (ok : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (ok x) && pairwise ok xs
/-- Register, lowest bit, number of bits. -/
abbrev Slice := Nat × Nat × Nat
def Slice.apart (a b : Slice) : Bool :=
  a.1 != b.1 || decide (a.2.1 + a.2.2 ≤ b.2.1) || decide (b.2.1 + b.2.2 ≤ a.2.1)
def Ranges.sound (rs : Ranges) (bits : Nat) : Bool := rs.all fun r => decide (r.1 ≤ r.2) && decide (r.2 < 2 ^ bits)

/-- Parts in increasing order, without overlap, inside the block, each at a multiple of its element size. -/
def partsSound (size : Nat) : Nat → List Part → Bool
  | _, [] => true
  | low, p :: ps => decide (low ≤ p.offset) && [1, 2, 4, 8].contains p.size && p.offset % p.size == 0 && decide (0 < p.count) &&
      decide (p.offset + p.size * p.count ≤ size) && p.valid.sound (8 * p.size) && partsSound size (p.offset + p.size * p.count) ps

/-- With `loose`, every gap between the parts and at the end is smaller than `align` and than 8, as real padding is. A larger gap may be a field that
the header forgot, and the function could destroy it unseen. Padding of 8 bytes beside a 16-byte number: leave out `loose`, or make it a `scratch` block. -/
def gapsSound (size align : Nat) : Nat → List Part → Bool
  | low, [] => decide (size < low + align)
  | low, p :: ps => decide (p.offset < low + align) && gapsSound size align (p.offset + p.size * p.count) ps

def Use.reads (u : Use) : Bool := u == .read || u == .update
/-- The register that the place itself starts from, if no pointer is loaded from memory. -/
def Place.direct : Place → Option Nat
  | .reg r => some r
  | .before p _ | .after p _ | .plus p _ _ _ => p.direct
  | .belowSP _ | .stored _ _ | .start _ | .thread _ => none
/-- What a place is counted from: a register, the stack pointer, or a pointer in memory. One pointer in memory can be written in
two ways, `.stored (.reg 0) 8` and `.stored (.after (.reg 0) 8) 0`; `split` gives the same for both. So checks compare roots, not places. -/
inductive Root | reg (r : Nat) | sp | stored (r : Root) (offset : Int) | moved (r : Root) (offset : Int) (q : Root) (at_ : Int) (size : Nat) | file | thread
  deriving DecidableEq
def Place.split : Place → Root × Int
  | .start d => (Root.file, d)
  | .thread d => (Root.thread, d)
  | .reg r => (Root.reg r, 0)
  | .belowSP n => (Root.sp, -(n : Int))
  | .stored p o => (Root.stored p.split.1 (p.split.2 + o), 0)
  | .before p n => (p.split.1, p.split.2 - n)
  | .after p n => (p.split.1, p.split.2 + n)
  | .plus p q o z => (Root.moved p.split.1 p.split.2 q.split.1 (q.split.2 + o) z, 0)
/-- Nothing starts below the stack pointer: those bytes belong to nobody. Arguments on the stack start at it or above. -/
def Place.notBelow (p : Place) : Bool := p.split.1 != Root.sp || decide (0 ≤ p.split.2)
/-- The pointer `o` bytes behind `p` is an element of a declared 8-byte part of a block that is read, and no block that shares these
bytes limits their values (`[(0, 0)]` beside a block that must be there would be an empty claim). In no part, with `loose`, the function could destroy it unseen.
If the block may be missing, so may what the pointer points to. -/
def pointerIn (blocks : List Block) (null : Bool) (p : Place) (o : Nat) : Bool :=
  (blocks.any fun c => c.place == p && c.use.reads && (!c.null || null) && c.parts.any fun q =>
    q.size == 8 && decide (q.offset ≤ o) && (o - q.offset) % 8 == 0 && decide (o < q.offset + 8 * q.count)) &&
  blocks.all fun c => c.place.split.1 != p.split.1 || c.parts.all fun q => q.valid.isEmpty ||
    decide (c.place.split.2 + (q.offset + q.size * q.count : Nat) ≤ p.split.2 + o) || decide (p.split.2 + o + 8 ≤ c.place.split.2 + q.offset)
/-- The `size`-byte number at `offset` behind `p` is an element of a part of a declared block that is read. -/
def numberIn (blocks : List Block) (p : Place) (offset size : Nat) : Bool :=
  blocks.any fun c => c.place == p && c.use.reads && c.parts.any fun q =>
    q.size == size && decide (q.offset ≤ offset) && (offset - q.offset) % size == 0 && decide ((offset - q.offset) / size < q.count)
/-- Every pointer from memory is one that `pointerIn` accepts, at a multiple of 8. -/
def Place.sound (blocks : List Block) (null : Bool) : Place → Bool
  | .start d => decide (0 < d) && decide (d < 2^54) && d % 4 == 0
  -- The first 16 bytes at the thread register belong to the C library.
  | .thread d => decide (16 ≤ d) && decide (d < 2^32)
  | .reg _ | .belowSP _ => true
  | .before p n | .after p n => decide (0 < n) && decide (n ≤ 65536) && p.sound blocks null
  | .stored p o => o % 8 == 0 && p.sound blocks null && pointerIn blocks null p o
  | .plus p q o z => p.single && q.single && p.sound blocks false && q.sound blocks false && numberIn blocks q o z && [1, 2, 4, 8].contains z &&
      p.split.1 != Root.sp && q.split.1 != Root.sp &&
      blocks.all fun c => !c.null || (c.place.split.1 != p.split.1 && c.place.split.1 != q.split.1)

def Block.sound (blocks : List Block) (b : Block) : Bool :=
  b.place.single && decide (0 < b.size) && decide (b.size ≤ 65536) && [1, 2, 4, 8, 16].contains b.align && b.size % b.align == 0 &&
    partsSound b.size 0 b.parts && b.place.sound blocks b.null && b.place.notBelow &&
    (!b.loose || b.use == .scratch || gapsSound b.size (min b.align 8) 0 b.parts) &&
    (match b.place with | .belowSP _ => !b.null | _ => true) &&
    -- Two blocks counted from one pointer: both `or null` or none. Else the claim is silent for NULL although one block says `or null`.
    blocks.all (fun c => c.place.split.1 != b.place.split.1 || c.null == b.null) &&
    (match b.place.direct with | some r => decide (r < 8) || (r == 8 && b.use == .fill) | none => true)

/-- `minus` counts bytes, so it is a number of elements only if an element has one byte. `chosen`: may the caller choose the
length of an array, with no word to the function? Only the header of the joint claim says `true` (`Joint.Header.sound`). Everywhere else `given` is refused: whether
`allowed` has the matching equation is not data. With `chosen` no equation is wanted: the statement then holds for every length that `allowed` permits, and `check` says so.
A `fill` array is refused all the same: a function that is not told the length can't fill the array. -/
def lengthSound (blocks : List Block) (a : ArrayArg) (chosen : Bool := false) : Bool :=
  match a.length with
  | .fixed n => decide (a.size * n ≤ 65536)
  | .reg r | .endAt r => decide (r < 8)
  | .sum k ts => decide (k ≤ 65536) && decide (ts.length ≤ 4) && ts.all fun t => decide (1 ≤ t.1) && decide (t.1 ≤ 4096) && decide (t.2 < 8)
  | .stored p o z => numberIn blocks p o z
  | .computed n plus over times => decide (0 < over) && decide (0 < times) && decide (plus ≤ 65536) && decide (over ≤ 65536) && decide (times ≤ 65536) &&
      (match n with
      | .reg r bits _ => decide (r < 8) && [8, 16, 32, 64].contains bits
      | .stored p o z signed => numberIn blocks p o z ||
          (p == a.place && o == 0 && z == a.size && a.use.reads && !signed && decide (over ≤ plus)))
  | .upTo stop limit => a.use.reads && !stop.isEmpty && stop.sound (8 * a.size) &&
      (match limit with
      | none => true
      | some (.reg r) => decide (r < 8)
      | some (.minus x y) => decide (x < 8) && decide (y < 8) && a.size == 1)
  | .given => chosen && (a.use == .read || a.use == .update)
  | .asMany _ _ _ => true      -- the array that it names is checked in `manySound`
  | .anywhere n => a.size == 1 && a.use == .read && decide (0 < n) && decide (8 * n ≤ 65536)
/-- An array behind a block that may be missing needs a length from the same block: then it has 0 elements if the block is missing.
Otherwise the claim would silently say nothing for the pointer 0. -/
def ArrayArg.sound (blocks : List Block) (a : ArrayArg) (chosen : Bool := false) : Bool :=
  let follows := match a.place, a.length with
    | .stored p _, .stored q _ _ | .before p _, .stored q _ _ | .after p _, .stored q _ _ => p == q
    | .stored p _, .computed (.stored q _ _ _) plus over _ | .before p _, .computed (.stored q _ _ _) plus over _
    | .after p _, .computed (.stored q _ _ _) plus over _ => p == q && decide (plus < over)      -- 0 elements for NULL
    | _, _ => false
  let inner := match a.place with | .stored p _ | .before p _ | .after p _ => some p | _ => none
  -- `follows` helps only for the block that holds the length, not for another `or null` block at the array itself.
  let there := blocks.all fun c => c.place.split.1 != a.place.split.1 || !c.null || (follows && inner == some c.place)
  [1, 2, 4, 8].contains a.size && a.use != .scratch && lengthSound blocks a chosen && a.place.sound blocks follows && a.place.notBelow && there &&
    (match a.place.direct with | some r => decide (r < 8) | none => true)
/-- `asMany` names a declared array: it starts at x`p`, has this element size, and has its end in x`r`. So it is never `asMany` itself: no circle. -/
def ArrayArg.manySound (arrays : List ArrayArg) (a : ArrayArg) : Bool :=
  match a.length with
  | .asMany p r z => arrays.any fun b => b.place == .reg p && b.size == z && b.length == .endAt r
  | _ => true
/-- With a table at any address, an 8-byte `LDR` at a fixed offset need not be aligned, whatever it reads (`alignedFor`). So the function may then read nothing whose
8-byte loads should be: no struct, no stack, nothing written. And every array beside it has elements of 1 byte. An array of larger elements that is counted from the
table's pointer makes that pointer a multiple of its element size: then the claim is silent for the other addresses, although the header says "any". For one at
another pointer this rule is stricter than needed. The table is not counted from SP: SP is a multiple of 16 in every usual call, so "any" would say nothing there and
only free loads from the alignment that they should state. -/
def ArrayArg.anywhereSound (blocks : List Block) (arrays : List ArrayArg) (maxStack : Nat) (a : ArrayArg) : Bool :=
  !a.anyAddress || (blocks.isEmpty && maxStack == 0 && a.place.split.1 != Root.sp && arrays.all fun b => b.use == .read && b.size == 1)

/-! ### Two places that can meet -/
/-- The largest value that the header permits for the `size`-byte number at `offset` behind `p`; `none` if it gives no limit. -/
def numberMost (blocks : List Block) (p : Place) (offset size : Nat) : Option Nat :=
  (blocks.flatMap fun c => if c.place == p && c.use.reads then
    (c.parts.filter fun q => q.size == size && decide (q.offset ≤ offset) && decide (offset < q.offset + q.size * q.count) && !q.valid.isEmpty).map
      fun q => q.valid.foldl (fun m r => max m r.2) 0 else []).head?
/-- The most bytes that the array can have; `none` if the header gives no limit. A number read with a sign is at most the same number without. -/
def ArrayArg.most (blocks : List Block) (a : ArrayArg) : Option Nat :=
  match a.length with
  | .fixed n => some (a.size * n)
  | .anywhere n => some (8 * n)
  | .stored p o z => (numberMost blocks p o z).map (a.size * ·)
  | .computed (.stored p o z _) plus over times => (numberMost blocks p o z).map fun m => a.size * ((m + plus) / over * times)
  | _ => none
/-- One entry for each area, in the order of `areas`. `count = none`: `size` is the size. Otherwise `size` is that of one element, and `count` says
how many there are. `most`: the most bytes that it can have, `none` without a limit. -/
structure Item where (place : Place) (size : Nat) (count : Option Length) (use : Use) (loose : Bool) (most : Option Nat)
def ArrayArg.item (blocks : List Block) (a : ArrayArg) : Item :=
  match a.length with
  | .fixed n => ⟨a.place, a.size * n, none, a.use, false, some (a.size * n)⟩
  | .anywhere n => ⟨a.place, 8 * n, none, a.use, false, some (8 * n)⟩
  | l => ⟨a.place, a.size, some l, a.use, false, a.most blocks⟩
/-- Two arrays have one number of elements for every call: one `Length`, or one counts the other. Two arrays `given` don't: the caller chooses each length by itself. -/
def Item.sameCount (a b : Item) : Bool := (a.count == b.count && a.count != some .given) || match a.count, b.count with
  | some (.endAt r), some (.asMany p q z) => a.place == .reg p && q == r && z == a.size
  | some (.asMany p q z), some (.endAt r) => b.place == .reg p && q == r && z == b.size
  | _, _ => false
def items (maxStack : Nat) (blocks : List Block) (arrays : List ArrayArg) : List Item :=
  ⟨.belowSP maxStack, maxStack, none, .scratch, false, some maxStack⟩ :: ((blocks.map fun b => (⟨b.place, b.size, none, b.use, b.loose, some b.size⟩ : Item)) ++
    arrays.map (ArrayArg.item blocks))
/-- `a` can reach the first byte of `b`, or `b` starts before `a`. -/
def Item.reaches (a b : Item) : Bool :=
  match a.most with
  | none => true
  | some n => decide (b.place.split.2 < a.place.split.2 + n)
/-- The same root, and the bytes overlap for the longest permitted arrays. An array without a limit has no end: in `a[1] = sum of a[0..n)` the
array grows over the written element, and without `meet` the claim would silently leave out every n above 1. Two places with different
roots are not compared: with x0 and x1 both written and nothing in `meet`, the call with x0 = x1 is not covered, and only the pass message can say so. Two arrays with one common end always meet: rule 1 below refuses them. -/
def Item.clash (a b : Item) : Bool :=
  decide (0 < a.size) && decide (0 < b.size) && a.place.split.1 == b.place.split.1 && a.reaches b && b.reaches a
/-- If one of two areas with one root is written and they can meet, `meet` names the pair. Otherwise `ApartAll` leaves out calls that the header does not
show, or it can never hold and the claim is empty, as for a written and a read block at one place. -/
def apartSound (meet : List (Nat × Nat × Meet)) (all : List Item) : Bool :=
  (List.range all.length).all fun j => (List.range j).all fun i =>
    match all[i]?, all[j]? with
    | some a, some b => !a.clash b || (!a.use.writes && !b.use.writes) || meet.any fun m => m.1 == i && m.2.1 == j
    | _, _ => true
/-- Two different positions, the smaller first, not the stack. Exactly one is written, none is scratch, no pair twice. With `same`, the
sizes are equal for every call, and the places do not exclude each other. -/
def meetSound (meet : List (Nat × Nat × Meet)) (all : List Item) : Bool :=
  pairwise (fun m n => m.1 != n.1 || m.2.1 != n.2.1) meet && meet.all fun m =>
    decide (0 < m.1) && decide (m.1 < m.2.1) &&
      match all[m.1]?, all[m.2.1]? with
      | some a, some b => a.use.writes != b.use.writes && a.use != .scratch && b.use != .scratch &&
          !a.loose && !b.loose &&   -- else a field of the read view may be "padding" of the written one
          -- `same` is true only for equal sizes. Two arrays: one element size and one number of elements. Else the claim is silent for most lengths.
          (m.2.2 == .any || (a.size == b.size && a.sameCount b &&
            (a.place.split.1 != b.place.split.1 || a.place.split.2 == b.place.split.2)))
      | _, _ => false
/-- The number of loads from memory on the way to a root. -/
def Root.depth : Root → Nat
  | .stored q _ => q.depth + 1
  | .moved p _ q _ _ => max p.depth q.depth + 1
  | _ => 0
/-- A place counted from `r`, now counted from `t` and `d` bytes further. Inside first: with p->next = p, p->next->next becomes p->next and then p. -/
def Root.put (r t : Root) (d : Int) : Root → Root × Int
  | .stored q o =>
      let b := Root.put r t d q
      if Root.stored b.1 (b.2 + o) = r then (t, d) else (.stored b.1 (b.2 + o), 0)
  | .moved p a q o z =>
      let b := Root.put r t d p
      let c := Root.put r t d q
      if Root.moved b.1 (b.2 + a) c.1 (c.2 + o) z = r then (t, d) else (.moved b.1 (b.2 + a) c.1 (c.2 + o) z, 0)
  | x => if x = r then (t, d) else (x, 0)
/-- Two places have one start: every place, now counted from one root for both. The deeper root is replaced, so one pass is enough. SP is never replaced by
another root: `oneRest` knows that SP is a multiple of 16, and would forget it. -/
def join (u v : Root × Int) : Root × Int → Root × Int :=
  let swap := decide (u.1.depth < v.1.depth) || (u.1 == .sp && v.1.depth == 0)
  let x := if swap then v else u
  let y := if swap then u else v
  fun c => let b := Root.put x.1 y.1 (y.2 - x.2) c.1; (b.1, b.2 + c.2)
/-- If two places may have one start, so may all that hangs on them: every pair that then meets, with a written side, needs its own entry, and
`.same` is one only if the two then have one start. Each entry is asked alone, not two that hold at once. Else "dst and src may be the same struct" is said, and the claim is silent for dst = src.
NOT checked: for `.any`, two structs that overlap without one start; and two structs that are
both only read, which have no entry in `meet`. There the message must say it. `Satisfiable` does not show it either: in its example the two lie apart. -/
def sameSound (meet : List (Nat × Nat × Meet)) (all : List Item) : Bool :=
  meet.all fun m => match all[m.1]?, all[m.2.1]? with
    | some u, some v =>
        let pos (c : Item) : Root × Int := join u.place.split v.place.split c.place.split
        let far (a b : Item) : Bool := match a.most with | none => true | some n => decide ((pos b).2 < (pos a).2 + n)
        (List.range all.length).all fun j => (List.range j).all fun i =>
          match all[i]?, all[j]? with
          | some a, some b =>
              !(decide (0 < a.size) && decide (0 < b.size) && (pos a).1 == (pos b).1 && far a b && far b a) ||
                (!a.use.writes && !b.use.writes) ||
                meet.any fun k => k.1 == i && k.2.1 == j && (k.2.2 == .any || (pos a).2 == (pos b).2)
          | _, _ => true
    | _, _ => false

/-! ### The table: what each register and each piece of memory is

Why: a header has a length `n` of 8 bytes at x0 - 7, and a text at x0. Each looks harmless. But an array of `n` elements lies below 2^55, so the last byte
of `n` is 0. That byte is the first byte of the text. So the claim speaks only of empty texts, and a function that does nothing passes as "returns the
address of the end of the text". The same happens with a register: if x1 is the end of a text and also a number of elements, that number is an address. -/
/-- The 8-byte pointers that are loaded on the way to a place. -/
def Place.loads : Place → List (Root × Int)
  | .stored p o => (p.split.1, p.split.2 + o) :: Place.loads p
  | .before p _ | .after p _ => Place.loads p
  | .plus p q _ _ => Place.loads p ++ Place.loads q
  | .reg _ | .belowSP _ | .start _ | .thread _ => []
/-- Where the number of a length lies in memory. -/
def Length.number : Length → Option (Root × Int × Nat)
  | .stored p o z | .computed (.stored p o z _) _ _ _ => some (p.split.1, p.split.2 + o, z)
  | _ => none
/-- Where the number lies that a place is moved by. -/
def Place.numberAt : Place → Option (Root × Int × Nat)
  | .plus _ q o z => some (q.split.1, q.split.2 + o, z)
  | _ => none
/-- What a register is. `endOf r size`: the address behind an array that is counted from `r` and has elements of `size` bytes. `limit`: an address that a
text does not pass. `count`: a number from which a length is computed. `bits`: a number with a range. `written`: the function may change the array or text. -/
inductive Role | start | endOf (r : Root) (size : Nat) (written : Bool) | limit (written : Bool) | count | bits
  deriving DecidableEq
/-- The registers that hold an address: pointers, ends, and x of `minus x y` if y holds an address (then x - y is a distance). One round for each array is enough. -/
def addressRegisters (blocks : List Block) (arrays : List ArrayArg) : List Nat :=
  let first := blocks.filterMap (·.place.direct) ++ arrays.filterMap (·.place.direct) ++
    arrays.filterMap fun a => match a.length with | .endAt r => some r | _ => none
  let more (known : List Nat) : List Nat := known ++ arrays.filterMap fun a => match a.length with
    | .upTo _ (some (.minus x y)) => if known.contains y && !known.contains x then some x else none
    | _ => none
  (List.range arrays.length).foldl (fun known _ => more known) first
/-- One row for each use of a register. -/
def registerRows (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) : List (Nat × Role) :=
  let addresses := addressRegisters blocks arrays
  (blocks.filterMap (·.place.direct) ++ arrays.filterMap (·.place.direct)).map (·, .start) ++
    (arrays.flatMap fun a => match a.length with
      | .reg r | .computed (.reg r _ _) _ _ _ | .upTo _ (some (.reg r)) => [(r, .count)]
      | .endAt r => [(r, .endOf a.place.split.1 a.size a.use.writes)]
      -- `a.use`, not the use of the array at x`p`: with `.same` the two are one array, and x`r` is then the end of a written one.
      | .asMany p r z => [(p, .start), (r, .endOf (.reg p) z a.use.writes)]
      | .sum _ ts => ts.map (·.2, .count)
      | .upTo _ (some (.minus x y)) => if addresses.contains y then [(x, .limit a.use.writes)] else [(x, .count), (y, .count)]
      | _ => []) ++
    inputs.map (·.reg, .bits)
/-- What a piece of memory is. `bytes`: elements of an array that is read; `own` is the element size if element 0 is the length of this array. -/
inductive Cell | field (valid : Ranges) | pointer | number | bytes (own : Option Nat)
  deriving DecidableEq
/-- `count` numbers of `size` bytes from `start` on; `none`: no limit. -/
structure Row where (root : Root) (start : Int) (size : Nat) (count : Option Nat) (cell : Cell)
def memoryRows (blocks : List Block) (arrays : List ArrayArg) : List Row :=
  (blocks.flatMap fun b => if b.use.reads then
    b.parts.map fun q => ⟨b.place.split.1, b.place.split.2 + q.offset, q.size, some q.count, .field q.valid⟩ else []) ++
  ((blocks.map (·.place) ++ arrays.map (·.place)).flatMap Place.loads).map (fun l => ⟨l.1, l.2, 8, some 1, .pointer⟩) ++
  (arrays.filterMap fun a => (Length.number a.length).map fun l => ⟨l.1, l.2.1, l.2.2, some 1, .number⟩) ++
  (arrays.filterMap fun a => (Place.numberAt a.place).map fun l => ⟨l.1, l.2.1, l.2.2, some 1, .number⟩) ++
  arrays.filterMap fun a => if a.use.reads then
    let own := match a.length with | .computed (.stored p 0 z _) _ _ _ => if p == a.place then some z else none | _ => none
    some ⟨a.place.split.1, a.place.split.2, a.size, (a.most blocks).map (· / a.size), .bytes own⟩ else none

/-! ### The three rules -/
/-- Two uses of one register that go together. One end for two arrays: only for two views of one array, with one element size; else the header hides that
the number of bytes is odd, or that the two arrays are one. One limit for two texts. A limit that is the end of an array: only if both are only read
(a written text that reaches its limit always overlaps the array), and only for elements of 1 byte (else the limit of a text in the array is always even). -/
def Role.agree : Role → Role → Bool
  | .endOf r z _, .endOf t y _ => r == t && z == y
  | .limit _, .limit _ => true
  | .limit w, .endOf _ z v | .endOf _ z v, .limit w => !w && !v && z == 1
  | a, b => a == b
/-- 1. Each register has one role. -/
def oneRole (rows : List (Nat × Role)) : Bool := pairwise (fun a b => a.1 != b.1 || a.2.agree b.2) rows
/-- (lower, higher): a text with an element at `minus x y` needs y < x, an array up to x`r` starts below x`r`. -/
def orderRows (arrays : List ArrayArg) : List (Nat × Nat) := arrays.filterMap fun a => match a.length, a.place.split with
  | .upTo _ (some (.minus x y)), _ => some (y, x)
  | .endAt r, (.reg p, o) => if 0 ≤ o then some (p, r) else none
  | _, _ => none
/-- 1b. No register is below itself, also through others: each round drops the pairs whose lower one has nothing below it, and in the end none is left. -/
def oneOrder (rows : List (Nat × Nat)) : Bool :=
  (rows.foldl (fun left _ => left.filter fun e => left.any fun d => d.2 == e.1) rows).isEmpty
/-- `a` ends before `b` begins. -/
def Row.before (a b : Row) : Bool := match a.count with | none => false | some n => decide (a.start + (a.size * n : Nat) ≤ b.start)
def Row.grid (a b : Row) : Bool := a.size == b.size && (a.start - b.start) % (a.size : Int) == 0
/-- 2. Two pieces that share a byte: are the same number and mean the same, or both are free. A pointer or a length may be a field; it is then
exactly one number of it. -/
def Row.agree (a b : Row) : Bool :=
  a.root != b.root || a.before b || b.before a ||
    match a.cell, b.cell with
    | .field v, .field w => (v.isEmpty && w.isEmpty) || (a.grid b && v == w)
    | .field _, .pointer | .pointer, .field _ | .field _, .number | .number, .field _ | .pointer, .pointer | .number, .number => a.grid b
    | .pointer, .number | .number, .pointer | .pointer, .bytes _ | .bytes _, .pointer => false
    | .bytes _, .bytes _ => true
    | .bytes _, .field v | .field v, .bytes _ => v.isEmpty
    | .bytes own, .number => own == some b.size && a.start == b.start
    | .number, .bytes own => own == some a.size && a.start == b.start
def oneMeaning (rows : List Row) : Bool := pairwise Row.agree rows
/-- Each place and the alignment that it must have. An array has that of its elements. -/
def alignments (blocks : List Block) (arrays : List ArrayArg) : List ((Root × Int) × Nat) :=
  (blocks.map fun b => (b.place.split, b.align)) ++ arrays.map fun a => (a.place.split, a.size)
/-- Places counted from one pointer: one that starts later has no larger alignment than an earlier one, unless it lies at a multiple of its own
alignment behind it. Else `tag : U8 @ x0`, `word : U64 @ x0 + 1` covers one x0 in eight. -/
def alignSound (all : List ((Root × Int) × Nat)) : Bool :=
  all.all fun a => all.all fun b => a.1.1 != b.1.1 || decide (b.1.2 ≤ a.1.2) || decide (b.1.2 ≤ 0) || decide (b.2 ≤ a.2) || (b.1.2 - a.1.2) % (b.2 : Int) == 0
/-- 3. One remainder of the pointer fits the alignments of all places that are counted from it: else no address fits. SP is a multiple of 16. -/
def oneRest (all : List ((Root × Int) × Nat)) : Bool :=
  pairwise (fun a b => a.1.1 != b.1.1 || (a.1.2 - b.1.2) % (min a.2 b.2 : Int) == 0) (((Root.sp, 0), 16) :: all) && alignSound all
/-- Pointers that are never a multiple of the largest alignment behind them: (pointer, remainder, alignment). Not refused, since it can be meant: a
pointer to a member at byte 4 of a struct, or a pointer with a tag. But the header must say "x0 is 4 more than a multiple of 8", see `shiftsTold`. -/
def shifted (blocks : List Block) (arrays : List ArrayArg) : List (Root × Nat × Nat) :=
  let all := alignments blocks arrays
  let roots := all.foldl (fun l a => if l.contains a.1.1 then l else l ++ [a.1.1]) []
  roots.filterMap fun r =>
    let top := all.foldl (fun t a => if a.1.1 == r && decide (t.2 < a.2) then (a.1.2, a.2) else t) ((0 : Int), (1 : Nat))
    let rest := (-top.1 % (top.2 : Int)).toNat
    if rest == 0 then none else some (r, rest, top.2)
/-- A text has an element that is no end mark. -/
def someFree (arrays : List ArrayArg) : Bool := arrays.all fun a => match a.length with
  | .upTo stop _ => decide (stop.foldl (fun next _ => stop.foldl (fun n r => if r.1 ≤ n then max n (r.2 + 1) else n) next) 0 < 2 ^ (8 * a.size))
  | _ => true
/-- The three rules. If `meet` says `.same` for a pair, rules 2 and 3 are asked again as if both had one start: else the message says "may be the same
struct", and no such call is covered. For `.any`, and for two pointers that are only read, nothing is asked again: the pass message must say it. -/
def rolesSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (all : List Item) : Bool :=
  let rows := memoryRows blocks arrays
  let places := alignments blocks arrays
  oneRole (registerRows blocks arrays inputs) && oneOrder (orderRows arrays) && oneMeaning rows && oneRest places && someFree arrays &&
    meet.all fun m => match m.2.2, all[m.1]?, all[m.2.1]? with
      | .same, some u, some v =>
          let j := join u.place.split v.place.split
          oneMeaning (rows.map fun r => { r with root := (j (r.root, r.start)).1, start := (j (r.root, r.start)).2 }) && oneRest (places.map fun p => (j p.1, p.2))
      | _, _, _ => true

/-! ### Registers and results -/
/-- The bits that an answer speaks of. A tag counts with both cases. -/
def Answer.slices : Answer → List Slice
  | .void => []
  | .bits r low w => [(r, low, w)]
  | .wide lo hi => [(lo, 0, 64), (hi, 0, 64)]
  | .input _ r | .elementAt _ _ r | .found _ _ r => [(r, 0, 64)]
  | .both a b => a.slices ++ b.slices
  | .either r low w _ _ a b => (r, low, w) :: (a.slices ++ b.slices)
/-- An element address needs an array at that register WITH that element size: `Answer.Holds` computes with its own `size`. Not in a table `anywhere`: there it would
count bytes, while the header counts numbers of 8 bytes. -/
def Answer.sound (arrays : List ArrayArg) : Answer → Bool
  | .void => true
  | .bits r low w => decide (r ≤ 17) && [8, 16, 32, 64].contains w && decide (low + w ≤ 64)
  | .wide lo hi => decide (lo ≤ 17) && decide (hi ≤ 17) && lo != hi
  | .input ptr r => decide (ptr < 8) && decide (r ≤ 17)
  | .elementAt size ptr r | .found size ptr r => decide (r ≤ 17) && arrays.any fun a => a.place == .reg ptr && a.size == size && !a.anyAddress
  | .both a b => (a.slices.all fun x => b.slices.all fun y => Slice.apart x y) && a.sound arrays && b.sound arrays
  | .either r low w m n a b => decide (r ≤ 17) && [8, 16, 32, 64].contains w && decide (low + w ≤ 64) &&
      !m.isEmpty && !n.isEmpty && m.sound w && n.sound w &&
      (m.all fun x => n.all fun y => decide (x.2 < y.1) || decide (y.2 < x.1)) && a.sound arrays && b.sound arrays
/-- Whatever case happens, the answer compares bits `low` to `low + w - 1` of x`r`. For a nested `either`: its own tag covers them (then its
ranges are listed for themselves), or both cases do. -/
def Answer.tells (r low w : Nat) : Answer → Bool
  | .both a b => Answer.tells r low w a || Answer.tells r low w b
  | .either q l v _ _ a b => (q == r && decide (l ≤ low) && decide (low + w ≤ l + v)) || (Answer.tells r low w a && Answer.tells r low w b)
  | c => c.slices.any fun x => x.1 == r && decide (x.2.1 ≤ low) && decide (low + w ≤ x.2.1 + x.2.2)
/-- Cases of `either` where the tag may have more than one value and the case itself does not give it: from the lowest bit, `width` bits of x`reg`
are any number in the ranges, and it may be that nothing compares it with the model. The check does not refuse this ("nonzero if they differ" is honest), but
the header must say `any of`, and the message must print it. Acceptance compares this list with the header. -/
def Answer.untold : Answer → List (Slice × Ranges)
  | .both a b => a.untold ++ b.untold
  | .either r low w m n a b =>
      let ofCase (rs : Ranges) (c : Answer) : List (Slice × Ranges) :=
        if (rs.all fun x => x.1 == x.2 && rs.head? == some x) || c.tells r low w
        then [] else [((r, low, w), rs)]
      ofCase m a ++ ofCase n b ++ a.untold ++ b.untold
  | _ => []
def RegBits.sound (top : Nat) (w : RegBits) : Bool :=
  decide (w.reg ≤ top) && decide (0 < w.bits) && decide (w.low + w.bits ≤ 64) && w.valid.sound w.bits

/-- No `plus`. Everywhere but in the joint claim's own arrays it is refused. -/
def ArrayArg.usual (a : ArrayArg) : Bool := a.place.single
/-- `plus` stands outermost or nowhere, and such an array holds single bytes: with larger elements the claim would be silent for each number that is no multiple. The number of its elements lies elsewhere. -/
def ArrayArg.movedSound (a : ArrayArg) : Bool := match a.place with
  | .plus .. => a.size == 1 && (match a.length with | .computed (.stored p ..) _ _ _ | .stored p .. => p.single | _ => true)
  | p => p.single

/-- A start anywhere in the address, including the operand of an indexed address. -/
def Place.hasStart : Place → Bool
  | .start _ => true
  | .reg _ | .belowSP _ | .thread _ => false
  | .stored p _ | .before p _ | .after p _ => p.hasStart
  | .plus p q _ _ => p.hasStart || q.hasStart

def Length.hasStart : Length → Bool
  | .stored p .. | .computed (.stored p ..) .. => p.hasStart
  | .fixed .. | .reg .. | .endAt .. | .sum .. | .computed (.reg ..) ..
  | .upTo .. | .given | .asMany .. | .anywhere .. => false

/-- Counted from the thread register, at any depth. -/
def Place.hasThread : Place → Bool
  | .thread _ => true
  | .reg _ | .belowSP _ | .start _ => false
  | .stored p _ | .before p _ | .after p _ => p.hasThread
  | .plus p q _ _ => p.hasThread || q.hasThread

def Length.hasThread : Length → Bool
  | .stored p .. | .computed (.stored p ..) .. => p.hasThread
  | .fixed .. | .reg .. | .endAt .. | .sum .. | .computed (.reg ..) ..
  | .upTo .. | .given | .asMany .. | .anywhere .. => false

def noThreads (bs : List Block) (as_ : List ArrayArg) : Bool :=
  bs.all (fun b => !b.place.hasThread) && as_.all (fun a => !a.place.hasThread && !a.length.hasThread)

/-- A place that may begin with `.start`: 8 bytes in the program file, the memory to which they point, and the memory to which a pointer in there leads, and so on.
That each such pointer stands in a struct of the header is the business of `Block.sound`. -/
def Place.startOK : Place → Bool
  | .start _ => true
  | .stored (.start _) o => o == 0
  | .stored p _ => p.startOK
  | p => !p.hasStart

def startsSound (blocks : List Block) (arrays : List ArrayArg) : Bool :=
  blocks.all (fun b => b.place.startOK && (!b.place.hasStart || (b.use == .read && !b.null && !b.loose)) &&
    (match b.place with
     | .start _ => b.size == 8 && b.align == 8 && (match b.parts with | [⟨0,8,1,[]⟩] => true | _ => false)
     | _ => true)) &&
  arrays.all fun a => a.place.startOK && (!a.place.hasStart ||
    (a.use == .read && (match a.length with | .fixed _ => true | _ => false))) &&
    (match a.place with | .start _ => false | _ => true)

def noStarts (bs : List Block) (as_ : List ArrayArg) : Bool :=
  bs.all (fun b => !b.place.hasStart) && as_.all (fun a => !a.place.hasStart && !a.length.hasStart)

/-- The check. The arguments have the names of those of `Works`. `maxStack`: the most stack bytes that
any call uses, see `bounded` in `Certified`; at most 8 MiB, the usual stack of a Linux program. `chosen`: see `lengthSound`. `starts` is enabled only by the joint header, which checks the permitted forms separately. -/
def Works.headerSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (kept : Nat) (answer : Answer) (results : List RegBits) (maxStack : Nat) (chosen : Bool := false) (starts : Bool := false) : Bool :=
  let places := (blocks.map (·.place) ++ arrays.map (·.place)).filter (·.direct.isSome)
  let all := items maxStack blocks arrays
  (starts || (noStarts blocks arrays && noThreads blocks arrays)) && arrays.all (fun a => a.usual || (chosen && a.movedSound)) &&
    decide (blocks.length ≤ 8) && blocks.all (Block.sound blocks) && arrays.all (fun a => a.sound blocks chosen && a.manySound arrays && a.anywhereSound blocks arrays maxStack) &&
    pairwise (· != ·) places && inputs.all (·.sound 7) &&
    pairwise (fun v w => Slice.apart (v.reg, v.low, v.bits) (w.reg, w.low, w.bits)) inputs &&
    meetSound meet all && apartSound meet all && sameSound meet all && rolesSound blocks arrays inputs meet all &&
    maxStack % 16 == 0 && decide (maxStack ≤ 2 ^ 23) && decide (kept ≤ 18) && answer.sound arrays && results.all (RegBits.sound 17)

/-- Every pair of areas that starts from one root. In the example of `Satisfiable` all other pairs lie apart, whatever `meet` or the uses say. Otherwise
an example with dst = src would hide that the premises contradict each other for dst ≠ src, also for two arrays that are only read. -/
def oneRoot (blocks : List Block) (arrays : List ArrayArg) : List (Nat × Nat × Meet) :=
  let all := items 0 blocks arrays
  (List.range all.length).flatMap fun j => (List.range j).filterMap fun i =>
    if all[i]?.map (·.place.split.1) == all[j]?.map (·.place.split.1) then some (i, j, .any) else none

/-- Every array that can have two elements has at least two. -/
def Long (blocks : List Block) : (more : List ArrayArg) → Rows more → Prop
  | [], _ => True
  | a :: more, x => ((match a.most blocks with | some n => decide (2 * a.size ≤ n) | none => true) = true → 2 ≤ x.1.length) ∧ Long blocks more x.2
/-- An ordinary call: all data lies at 2^32 or above, as on Linux, and has less than 2^32 bytes together. So no number of elements is an address. -/
def Ordinary (blocks : List Block) (arrays : List ArrayArg) (s : State) (xs : Ins blocks) (ys : Rows arrays) : Prop :=
  let data := areas s blocks xs ++ arrayAreas s arrays ys
  (∀ a ∈ data, 2^32 ≤ a.start.toNat) ∧ (data.map (·.size)).sum < 2^32 ∧ Long blocks arrays ys

/-- Acceptance demands a proof of this besides `headerSound = true`: ONE start state meets every premise, with every block there, at least one
element in every array, different pointers apart, the largest stack (`maxStack`) lent, and the call is `Ordinary`. It finds premises that contradict each other, which no
list of checks can. It says that ONE call is covered, not that the usual calls are, and nothing about a pointer that is NULL, an array without
elements, or two pointers that are equal. A header whose `allowed` says that one of two pointers is always NULL has no `Satisfiable`; the tool
refuses it with that reason (two certificates instead). If `allowed` says that two pointers are equal: declare one block.
If the largest stack is used only when a block is missing or an array is empty: let `stack` be constant. -/
def Satisfiable (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays),
    let n := stack s xs ys
    let data := areas s blocks xs ++ arrayAreas s arrays ys
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧ allowed s xs ys ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ data, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: data) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: data.map fun a => { a with written := true }) ∧
    Ordinary blocks arrays s xs ys

/-- The listing states the alignment of each access. With a table at any address (`.anywhere`), an 8-byte `LDR` at a fixed offset may state 1: then nothing is said about its
alignment, whatever area it reads. The message must name each of these loads: every `LDR` of an x register at a fixed offset in `f` for which the listing states 1.
No field of `Certified` lists them, so Lean does not see it if the message forgets one. Without such a table: `Code.aligned`. -/
def alignedFor (arrays : List ArrayArg) (f : Code) : Bool :=
  match arrays.any ArrayArg.anyAddress with
  | true => f.alignedTables
  | false => f.aligned
/-- Everything that must be proved about one function. `Works` alone can be true and empty: if an instruction in a listing does not fit its
word, `Loaded` is false, and only `satisfiable` notices. Outside Lean the tool compares the address and the words of `f` and of all `reaches`
with your program file. `value` is your model: nobody but you can say that it is what you want. -/
structure Certified (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) (anyOf : List (Slice × Ranges))
    (shifts : List (Root × Nat × Nat))
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  /-- The alignments that the listings state are true, for the function and for all that it calls. Only with a table at any address, and only in `f`, an 8-byte `LDR` may
  state none: see `alignedFor`. Without such a table this is `(f :: reaches).all Code.aligned`. -/
  aligned : (alignedFor arrays f && reaches.all Code.aligned) = true
  /-- Every call that the claim covers uses at most `maxStack` bytes, a multiple of 16. -/
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → allowed s xs ys → stack s xs ys ≤ maxStack ∧ stack s xs ys % 16 = 0
  /-- The model, the condition, the stack size and the number of steps look at x0 to x7, the blocks and the arrays, and at nothing else. Otherwise a condition like
  `x9 = x0 + x1` would let a function pass that returns whatever the caller left in x9. -/
  named : ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) → value s = value t ∧ allowed s = allowed t ∧ stack s = stack t ∧
    steps.map (fun k => k s) = steps.map (fun k => k t)
  /-- The tags with several values that the answer may not compare with the model, in the order of `untold`. Acceptance takes `anyOf` from the words
  `any of` in the header, NEVER from `untold`: then a header without these words has `[]`, and this field is false. The generator's message and
  `tools/open_door/check` print each one. -/
  told : answer.untold = anyOf
  /-- The pointers that are never aligned. Acceptance takes `shifts` from the words "x0 is 4 more than a multiple of 8" in the header, NEVER from `shifted`.
  The generator's message and `tools/open_door/check` print each one. -/
  shiftsTold : shifted blocks arrays = shifts
  satisfiable : Satisfiable f reaches blocks arrays inputs meet allowed stack maxStack
  works : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value

/- `Satisfiable` is not computed: it needs a proof with a concrete start state. A length `given` is refused here: the check cannot see its equation. Only the joint claim takes it, for every length that `allowed` permits. -/
/-! ## What the kernel computes for the header, in short
* Registers. Of blocks and arrays: at most x7, or x8 for a `fill` block; all places different. What one register may be at the same
  time: `Role.agree`. Two entries of `inputs` share no bit. Of `results`: at most x17.
  `kept ≤ 18`. With `free18`, the header says `keeps abi except x18`.
* Blocks: at most 8; `0 < size ≤ 65536`; `align` is 1, 2, 4, 8 or 16 and divides `size`; `null` not with `.belowSP`.
* Parts: size 1, 2, 4 or 8, in increasing order, no overlap, inside `size`, offset a multiple of the size.
* `.stored p o`: 8 bytes at a multiple of 8 inside a declared block that is read (for a length: a part of that block). A block
  reached through an `or null` block is `or null`.
* Arrays: size 1, 2, 4 or 8; `use` not `scratch`; `size * n ≤ 65536` for `fixed n`; `sum` starts at most at 65536 and has at most 4 terms with factors 1 to 4096.
  `computed`, `upTo`: see `lengthSound`. `given`: refused, but for the joint claim. `asMany p r size`: an array of `size`-byte elements at x`p` with `.endAt r` is declared.
  `anywhere n`: size 1, only read, `0 < n`, `8 * n ≤ 65536`; not counted from SP; no blocks, no stack, every other array only read and with elements of 1 byte; no element
  address in it as a result.
* `meet`: `0 < i < j`, both exist, exactly one is written; never a scratch block. Both written and perhaps equal: two certificates, see `Meet`.
* Values: `lo ≤ hi < 2^bits`; a word has `0 < bits`, `low + bits ≤ 64`.
Not looked at: `allowed`, `value`, `stack`, `steps`, two areas with different pointers (except the pairs in `meet`), and `Chain`, which has no check. -/
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
