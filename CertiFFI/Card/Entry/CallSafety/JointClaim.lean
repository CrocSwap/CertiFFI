/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.WorksVars
import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere
import CertiFFI.Card.Entry.CallSafety.LibraryC
import CertiFFI.Card.Entry.CallSafety.JumpForm
import CertiFFI.Card.Entry.CallSafety.WorksVector
import CertiFFI.Card.Entry.CallSafety.WorksStructs
import CertiFFI.Card.Entry.CallSafety.WorksLists
import CertiFFI.Card.Entry.CallSafety.NoMember
import CertiFFI.Card.Entry.CallSafety.ThreadRead
/-! # One claim for all abilities. Definitions only; the form, nothing is proved here.
Every part can be left out. What is left out is an empty list, `none` or `false`, and adds no condition and no exception to the claim.

FIVE RULES OF THE FORM
1. A model gets numbers and contents (`Seen`, `Held`), never the state. So it can't look at the guard, at a variable that nobody named, or at the library's memory.
2. All memory is ONE list of areas, computed from the call: stack, structs, arrays, slot and guard, tables, variables, arrays of structs, the texts behind their fields, the nodes of lists, in this order. A new kind of memory gets a field in `Held` and `Left`,
   a function that gives its areas, and one line each in `given`, `allAreas` and `Left.Holds`.
3. A called function has ONE record, `Described`, in the words of a proved one; how it is reached and what it may do besides stands in `Assumption`. An ability that is not there yet is a
   type with one constructor (`Outside`), not a field that one could fill halfway.
4. The end is stated in ONE place, `Ends`: for EVERY return that a called function can come to, and at least one comes, but for a function with `mayEnd`; again at each call.
5. The calls and what came back are ONE list, `History`. What depends on the way so far is a function of it: the list of calls, the bytes that our own steps may touch, and WHICH MEMORY BELONGS TO THE LIBRARY. It can't be a function of what stands in memory: after `malloc` and after `opendir` the same bytes can stand everywhere, and once the block is ours, once the library's.

LEAN KNOWS NEITHER THE PROGRAM FILE NOR THE FUNCTIONS THAT ARE ASSUMED. Nothing is said about interrupted runs. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## 1. Vector registers -/
/-- `kept`: our own instructions leave V0 to V31 alone, as in `Works`; a called function may still change what the calling convention lets it change. `used`: it works with them and keeps what the calling convention asks, as in `WorksVector`.
`float`: besides, arguments of these widths (32 or 64) stand in v0, v1, ..., and with `some w` the result in the low `w` bits of v0. Then FPCR = 0 at the call and at the return. Without `float` nothing is said about FPCR, and nothing is ever said about FPSR: a comparison
of doubles where one is a NaN can set a bit there. -/
inductive Vectors | kept | used | float (args : List Nat) (result : Option Nat)
def Vectors.any : Vectors → Bool | .kept => false | _ => true
def Vectors.args : Vectors → List Nat | .float ws _ => ws | _ => []
def Vectors.result : Vectors → Option Nat | .float _ r => r | _ => none
def Vectors.Control : Vectors → State → Prop | .float _ _, s => s.regs.FPCR = 0#64 | _, _ => True
def Floats : List Nat → Type | [] => Unit | w :: ws => BitVec w × Floats ws
def lane (s : State) (i w : Nat) : BitVec w := if h : i < 32 then (s.regs._Z[i]).extractLsb' 0 w else 0
def floatsOf (s : State) : (i : Nat) → (ws : List Nat) → Floats ws | _, [] => () | i, w :: ws => (lane s i w, floatsOf s (i + 1) ws)
def FloatResult : Option Nat → Type | none => Unit | some w => BitVec w
def FloatResult.Holds (t : State) : (r : Option Nat) → FloatResult r → Prop | none, _ => True | some w, x => lane t 0 w = x

/-! ## 2. What a model sees and gives, for our function and for one that it calls -/
/-- What a call did with blocks, AS ITS DESCRIPTION SAYS IT: the new ones (address, bytes asked for), and the addresses that are gone. A record beside the states, for memory doesn't show it: a buffer that grows at its place has the same address afterwards. Empty for all functions but those with `.told`. -/
structure Dealt where (new : List (BitVec 64 × Nat)) (gone : List (BitVec 64))
def Dealt.none : Dealt := ⟨[], []⟩
/-- What came back from a listed call: which assumption, x0 and x1, and the lower half of v0. `dealt`: the blocks that it handed out or took back, for a function with `.told`; so a model can name the new address in a later call. `errno`: its value at that return, if our own function works with `errno` (then it could read it there), otherwise `none`.
`left`: what stood in the memory that the DESCRIPTION of the called function names, when this call came back: one list of bytes for each block, then one for each array, in the order of the description (`leftBy`). It is READ FROM THE RUN, as x0 is; the description need not promise it; WHAT these bytes are, only the description says. An array that is changed in place and whose end is marked in its contents or by a pointer shows nothing. `Reply.word` and `Reply.element` take a number out of it. -/
structure Reply where (number : Nat) (x0 x1 : BitVec 64) (v0 : BitVec 64) (errno : Option (BitVec 32)) (dealt : Dealt) (left : List (List (Option (BitVec 8))))
/-- The `n`-byte number that begins at byte `at_` of list `k` of `left`, lowest byte first. `none` if one of its bytes is not there, never silently 0. A model that gives `True` for `none` promises nothing in that case. -/
def Reply.word (r : Reply) (k at_ n : Nat) : Option (BitVec (n * 8)) :=
  let bytes := (((r.left[k]?).getD []).drop at_).take n
  if bytes.length = n ∧ bytes.all (·.isSome) = true then some (Versions.pack (fun i => ((bytes[i]?).join).getD 0) n) else none
/-- x0 to x7, the declared arguments in v0, v1, ..., and what came back so far from the calls that the header lists: none at the start, none ever if it lists none. -/
structure Seen (floats : List Nat) where (x : Args) (v : Floats floats) (replies : List Reply)
def seen (ws : List Nat) (s : State) (replies : List Reply := []) : Seen ws := ⟨argsOf s, floatsOf s 0 ws, replies⟩
/-- `errno`, if our own function reads or writes it (`e`). -/
def Errno : Bool → Type | false => Unit | true => BitVec 32
def Errno.Holds (V : Bytes) (at_ : BitVec 64) : (e : Bool) → Errno e → Prop | false, _ => True | true, x => Versions.wordView V at_ 4 x
/-- Bytes that are only read, and whose number is read out of the bytes themselves: an entry whose first byte says how long it is, a list with its length in the head. `long xs = some n`: the bytes `xs`, or more
bytes that begin so, are `n` bytes long. `none`: that can't be said yet, or it is no such thing. -/
structure CodedArg where (place : Place) (long : List (BitVec (1 * 8)) → Option Nat)
/-- What the author proves about `long`: once the bytes are complete, more bytes behind them change nothing. Then memory fixes the contents (`CodedGiven.unique` in JointFacts). -/
def CodedArg.Settled (c : CodedArg) : Prop := ∀ xs ys, c.long xs = some xs.length → xs <+: ys → c.long ys = some xs.length
/-- At the call `xs` stands there and can be read, and it is complete. -/
structure CodedGiven (c : CodedArg) (s : State) (xs : List (BitVec (1 * 8))) : Prop where
  there : c.place.address s ≠ 0
  complete : c.long xs = some xs.length
  low : (c.place.address s).toNat + xs.length ≤ 2^55
  read : Access.ReadGrant s (c.place.address s) xs.length
  bytes : ∀ i (h : i < xs.length), memory s (c.place.address s + BitVec.ofNat 64 i) = some xs[i]
def Codes : List CodedArg → Type | [] => Unit | _ :: cs => List (BitVec (1 * 8)) × Codes cs
def CodedAll (s : State) : (cs : List CodedArg) → Codes cs → Prop | [], _ => True | c :: cs, x => CodedGiven c s x.1 ∧ CodedAll s cs x.2
def codedAreas (s : State) : (cs : List CodedArg) → Codes cs → List Area | [], _ => [] | c :: cs, x => ⟨false, c.place.address s, x.1.length⟩ :: codedAreas s cs x.2
/-- A block of new memory that our function hands on at its end, and its contents; `none`: nothing is said about this byte. What a DESCRIBED function says of `fresh` has no effect: only `malloc`, `calloc`, `realloc` and `reallocarray` hand out blocks. -/
structure Fresh where (at_ : BitVec 64) (bytes : List (Option (BitVec 8)))
/-- Contents of the described memory at the call. -/
structure Held (bs : List Block) (as_ : List ArrayArg) (vs : List Variable) (e : Bool := false) (cs : List CodedArg := []) (ts : List StructArray := []) (ls : List ListArg := []) where (blocks : Ins bs) (arrays : Rows as_) (vars : Before vs) (errno : Errno e) (coded : Codes cs) (structs : StructRows ts) (lists : ListRows ls)
/-- Contents afterwards, of what the function may change. -/
structure Left (bs : List Block) (as_ : List ArrayArg) (vs : List Variable) (e : Bool := false) (ts : List StructArray := []) (ls : List ListArg := []) where (blocks : Outs bs) (arrays : Results as_) (vars : After vs) (errno : Errno e) (structs : StructResults ts) (lists : ListResults ls)
/-- What a return gives: the result in registers, the result in v0, and the memory. -/
structure Gives (answer : Answer) (float : Option Nat) (bs : List Block) (as_ : List ArrayArg) (vs : List Variable) (e : Bool := false) (ts : List StructArray := []) (ls : List ListArg := []) where
  result : answer.Value
  float : FloatResult float
  left : Left bs as_ vs e ts ls
  fresh : List Fresh
def Left.Holds {bs : List Block} {as_ : List ArrayArg} {vs : List Variable} {e : Bool} {cs : List CodedArg} {ts : List StructArray} {ls : List ListArg} (base errnoAt : BitVec 64) (s : State) (V : Bytes) (m : Held bs as_ vs e cs ts ls) (l : Left bs as_ vs e ts ls) : Prop :=
  BlocksAfter s V bs m.blocks l.blocks ∧ ArraysAfter s V as_ m.arrays l.arrays ∧ VariablesAfter base s V vs l.vars ∧ Errno.Holds V errnoAt e l.errno ∧ AllStructsAfter s V ts m.structs l.structs ∧ AllListsAfter s V ls m.lists l.lists
/-- Arrays that may be NULL (`nullable`, by position): there the contents are `[]` and no memory is asked for. A text that is there is never `[]`, for its end belongs to it. The others: `Supply`. -/
def SupplySome (nullable : List Nat) (E : Env) (s : State) : (i : Nat) → (more : List ArrayArg) → Rows more → Prop
  | _, [], _ => True
  | i, a :: more, x => (if i ∈ nullable ∧ a.place.address s = 0 then x.1 = [] else ArrayGiven a E s x.1) ∧ SupplySome nullable E s (i + 1) more x.2
def Supplies (nullable : List Nat) (E : Env) (s : State) (arrays : List ArrayArg) (ys : Rows arrays) : Prop :=
  match nullable with | [] => Supply E s arrays ys | l => SupplySome l E s 0 arrays ys
/-- Only a text that is read, without a limit, and not one that begins at a `plus`: that address is no pointer of the caller. -/
def nullableSound (arrays : List ArrayArg) (nullable : List Nat) : Bool := nullable.all fun i => match arrays[i]? with
  | some a => a.usual && a.use == .read && (match a.length with | .upTo _ none => true | _ => false) | none => false

/-! ## 3. Functions that are assumed -/
/-- One call that came back: the number of the assumption, the first state in the called function, and its return. -/
structure Call where (number : Nat) (first back : State) (dealt : Dealt)
/-- The calls so far, the latest one first. -/
abbrev History := List Call
/-- The memory that is not ours, AFTER THE CALLS `h`. `bytes h`: what belongs to the called functions themselves, the C library's memory and that of an allocator of the program; also every address that the library may ever hand out and where no memory
is yet. `errno`: its address. `given h p m`: a block of `m` bytes is given out at `p`, with ALL its bytes (`m` is chosen by the library). `whole`: fixed for the run: the library's bytes at the start, and every block that the caller handed over. The claim
is about all of them, and "for all" stands AFTER "for all start states". For the real library there is one: a run without interrupts is determined by its start, each call makes the history longer, so `bytes h` can be what the library
owned after exactly these calls. For a history that never happens it may be anything. -/
structure Own where
  bytes : History → BitVec 64 → Prop
  errno : BitVec 64
  given : History → BitVec 64 → Nat → Prop
  whole : BitVec 64 → Prop
  /-- `comes h v t r`: after the calls `h`, a call with system calls that begins in `v` can come back in `t`, and has then dealt with blocks as the record `r` says. ANY relation: the claim is about every one that keeps the description. It says nothing about the machine: that the real returns are among
  these is a premise of the theorem about interrupted runs, not of this claim. -/
  comes : History → State → State → Dealt → Prop
/-- How many bytes a call asks for, by the numbers of its argument registers: one register (`malloc`), or the product of two (`calloc`), as a natural number, so nothing is lost. `bits`: the function reads all 64 bits of the register, or the low 32. -/
inductive Size
  | reg (r : Nat) (bits : Nat := 64)
  | times (r q : Nat) (rBits qBits : Nat := 64)
  deriving DecidableEq
def Size.of (v : State) : Size → Nat
  | .reg r w => (arg w v r).toNat
  | .times r q w u => (arg w v r).toNat * (arg u v q).toNat
/-- The product fits into the width in which the function multiplies: 32 bits if one of the two factors has 32, else 64. OUR function owes it at the call of an allocator of the program's own. So nothing is assumed about a call in which the product overflows. -/
def Size.fits (v : State) (z : Size) : Prop :=
  match z with
  | .reg .. => True
  | .times _ _ w u => z.of v < 2^(if w = 32 ∨ u = 32 then 32 else 64 : Nat)
theorem Size.reg64 (v : State) (r : Nat) :
    (Size.reg r).of v = (arg 64 v r).toNat := rfl
theorem Size.times64 (v : State) (r q : Nat) :
    (Size.times r q).of v = (arg 64 v r).toNat * (arg 64 v q).toNat := rfl

/-- What is ASSUMED about the address of a new block. `.c`: what C promises for this size. `.every a`: a multiple of `a`, whatever the size. For an allocator of the program's own the author says it, and nobody has compared it with the code of the allocator. -/
inductive Align | c | every (a : Nat) deriving DecidableEq
def Align.holds : Align → Nat → Nat → Prop
  | .c, p, n => ∀ a ∈ [1, 2, 4, 8, 16], a ≤ n → p % a = 0
  | .every a, p, _ => p % a = 0
theorem Align.c_holds (p n : Nat) :
    Align.c.holds p n ↔ ∀ a ∈ [1, 2, 4, 8, 16], a ≤ n → p % a = 0 := Iff.rfl

/-- What a function does with blocks of memory, by the numbers of its argument registers: nothing; it `gives` one (`malloc`, `calloc`); it `takes` one back (`free`); it `moves` one (`realloc`, `reallocarray`). A new block, or NULL, comes back in x0. -/
inductive Blocks
  | none
  | gives (size : Size) (align : Align := .c)
  | takes (pointer : Nat)
  | moves (pointer : Nat) (size : Size) (align : Align := .c)
  /-- An assumed function that hands out new blocks, or takes some back, ANYWHERE: its description says which (`Says.dealing`). A helper that appends to a buffer with room left writes into a block that it may take back: tell it as gone and new at the same address. Then `Fair` asks for an answer without a block there, too, so "with room it always succeeds" can't be said. `may`: the places where a block may stand that it takes back. `align`: every new block stands at a multiple of it. -/
  | told (may : List Place) (align : Nat)
  deriving DecidableEq
/-- What a called function may do outside of our memory. `quiet`: no system call. `system`: it may make system calls, and deals with blocks as it says. So nobody can write "new memory, but no system call". -/
inductive Outside | quiet | system (blocks : Blocks)  deriving DecidableEq
def Outside.allocates : Outside → Bool | .quiet | .system .none => false | .system _ => true
/-- It can hand out a new block. `free` only takes one back. Each kind stands here by itself, so whoever adds one has to say it. -/
def Outside.handsOutAny : Outside → Bool
  | .quiet | .system .none | .system (.takes _) => false
  | .system (.gives _ _) | .system (.moves _ _ _) | .system (.told _ _) => true
/-- Blocks (address, size ASKED FOR) that a call from `v` to `t` hands out, and addresses that it takes back. After NULL from `realloc` the old block is still ours. -/
def Outside.handsOut : Outside → State → State → List (BitVec 64 × Nat)
  | .system (.gives z _), v, t | .system (.moves _ z _), v, t => if arg 64 t 0 = 0 then [] else [(arg 64 t 0, z.of v)]
  | _, _, _ => []
def Outside.takesBack : Outside → State → State → List (BitVec 64)
  | .system (.takes r), v, _ => if arg 64 v r = 0 then [] else [arg 64 v r]
  | .system (.moves r _ _), v, t => if arg 64 t 0 = 0 ∨ arg 64 v r = 0 then [] else [arg 64 v r]
  | _, _, _ => []
/-- The same two lists for one call of the history: with `.told` out of the record. -/
def Call.new (c : Call) : Outside → List (BitVec 64 × Nat) | .system (.told ..) => c.dealt.new | o => o.handsOut c.first c.back
def Call.gone (c : Call) : Outside → List (BitVec 64) | .system (.told ..) => c.dealt.gone | o => o.takesBack c.first c.back
/-- `q` lies in one of these blocks (address, size). -/
def InBlocks (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := ∃ b ∈ bs, bytes b.1 b.2 q
/-- `q` lies in the block that was given out at `p`, with all its bytes. -/
def Own.Block (own : Own) (h : History) (p q : BitVec 64) : Prop := ∃ m, own.given h p m ∧ Claim.bytes p m q
def Own.Same (own : Own) (h k : History) : Prop := (∀ q, own.bytes k q ↔ own.bytes h q) ∧ ∀ p m, own.given k p m ↔ own.given h p m
/-- In a function that calls no allocator the library's memory is the same all the time. -/
def Own.Steady (own : Own) : Prop := ∀ h k, own.Same h k
/-- The start. `handed`: the blocks that the caller hands over. -/
def Own.Starts (own : Own) : (handed : List (BitVec 64 × Nat)) → Prop
  | [] => ∀ q, own.whole q ↔ own.bytes [] q
  | bs => ∀ q, own.whole q ↔ own.bytes [] q ∨ ∃ b ∈ bs, own.Block [] b.1 q
/-- A heap in order: no block stands at address 0, each block given out has at least one byte and one size, none lies in the library's memory, and no two share a byte. A premise at the start; that every call keeps it is proved. -/
structure Own.Tidy (own : Own) (h : History) : Prop where
  pos : ∀ p m, own.given h p m → p ≠ 0 ∧ 1 ≤ m
  one : ∀ p m k, own.given h p m → own.given h p k → m = k
  out : ∀ p m, own.given h p m → ∀ q, Claim.bytes p m q → ¬ own.bytes h q
  apart : ∀ p m p' k, own.given h p m → own.given h p' k → p ≠ p' → ∀ q, Claim.bytes p m q → ¬ Claim.bytes p' k q
/-- What a program may give back: a block that is given out, and that came from the caller or out of the library's memory. Otherwise a function could free a block of somebody else. -/
def Own.Ours (own : Own) (h : History) (p : BitVec 64) : Prop := ∃ m, own.given h p m ∧ ∀ q, Claim.bytes p m q → own.whole q
/-- The first `n` bytes are there: ordinary memory that can be read and written. FIRST VERSION: this says that the pages of a new block are in memory when the function comes back. Linux brings in most pages of new memory only when they are
first touched; such a run isn't covered, and for new memory that is the usual case. `check` prints it. -/
structure Usable (t : State) (p : BitVec 64) (n : Nat) : Prop where
  read : Access.ReadGrant t p n
  write : ∀ i < n, StoreAccess t (p + BitVec.ofNat 64 i) 1
/-- After the calls `h` a new block of `m` bytes stands at `p`, of which `n` were asked for. It came out of `from_`, and the blocks `had` are still given out. C promises a multiple of 1, 2, 4, 8 or 16, as far as that is not larger than `n`. -/
structure Own.New (own : Own) (h : History) (from_ : BitVec 64 → Prop) (had : BitVec 64 → Nat → Prop) (t : State) (p : BitVec 64) (n m : Nat) (align : Align := .c) : Prop where
  some : p ≠ 0#64
  size : n ≤ m ∧ 1 ≤ m ∧ p.toNat + m ≤ 2^55
  aligned : align.holds p.toNat n
  outOf : ∀ q, Claim.bytes p m q → from_ q
  notErrno : ∀ q, Claim.bytes p m q → ¬ Claim.bytes own.errno 4 q
  bytes : ∀ q, own.bytes h q ↔ from_ q ∧ ¬ Claim.bytes p m q
  given : ∀ p' k, own.given h p' k ↔ had p' k ∨ (p' = p ∧ k = m)
  usable : Usable t p n
/-- As `Own.New`, for several blocks at once: (address, bytes asked for, bytes given). They come out of `from_`, share no byte, and each has at least one byte. -/
structure Own.NewAll (own : Own) (h : History) (from_ : BitVec 64 → Prop) (had : BitVec 64 → Nat → Prop) (t : State) (align : Nat) (bs : List (BitVec 64 × Nat × Nat)) : Prop where
  each : ∀ b ∈ bs, b.1 ≠ 0#64 ∧ 1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.1.toNat + b.2.2 ≤ 2^55 ∧ b.1.toNat % align = 0 ∧ (∀ q, Claim.bytes b.1 b.2.2 q → from_ q ∧ ¬ Claim.bytes own.errno 4 q) ∧ Usable t b.1 b.2.1
  apart : bs.Pairwise fun a b => ∀ q, Claim.bytes a.1 a.2.2 q → ¬ Claim.bytes b.1 b.2.2 q
  bytes : ∀ q, own.bytes h q ↔ from_ q ∧ ¬ ∃ b ∈ bs, Claim.bytes b.1 b.2.2 q
  given : ∀ p k, own.given h p k ↔ had p k ∨ ∃ b ∈ bs, b.1 = p ∧ b.2.2 = k
/-- What the library can't take away from us: everything outside its memory, and `errno`. FOR `system`: from the start to a call it stays so; for ONE call after the calls `h` it is everything outside `own.bytes h`, without the block that the call takes back. -/
def Own.leaves (own : Own) (q : BitVec 64) : Prop := ¬ own.whole q ∨ Claim.bytes own.errno 4 q
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf) in
/-- FOR `system`: what was ours ALL the time from `s` to `t` is still ordinary memory and can still be written. The page tables may be others. It says nothing about rights that are gained, or about other memory. -/
structure StaysFor (P : BitVec 64 → Prop) (s t : State) : Prop where
  normal : ∀ q, P q → NormalLeaf (seeReset s) q → NormalLeaf (seeReset t) q
  write : ∀ b n, (∀ j < n, P (b + BitVec.ofNat 64 j)) → StoreAccess s b n → StoreAccess t b n
/-- HOW THE LIBRARY'S MEMORY GOES ON over the call `c`, after the calls `h`. THE ONLY PLACE that says it, for every assumed function. A function that deals with no blocks leaves everything as it is; the library may get memory for itself, for `bytes` holds
such addresses from the start. New memory: NULL and nothing has changed, or a block out of the library's memory; its contents are unknown. A block that goes back becomes the library's with all its `m` bytes, and it is no longer given out, so it can't go back twice. NULL from `realloc`: the old block has the same contents. AFTER THE CALL EVERYTHING CAN STILL BE USED THAT DID NOT BELONG TO THE LIBRARY BEFORE IT, BUT FOR THE BLOCKS THAT IT TOOK: said once for all of it together, also for a range that crosses the border of a block.
Only bytes that could be read at the call are compared: the block may be larger than what was asked for, and nobody promises that the rest is in memory. -/
def Own.GoesOn (own : Own) (h : History) (c : Call) : Outside → Prop
  | .quiet | .system .none => own.Same h (c :: h)
  | .system (.gives z al) => (arg 64 c.back 0 = 0 ∧ own.Same h (c :: h)) ∨ ∃ m, own.New (c :: h) (own.bytes h) (own.given h) c.back (arg 64 c.back 0) (z.of c.first) m al
  | .system (.takes r) => (arg 64 c.first r = 0 → own.Same h (c :: h)) ∧ (arg 64 c.first r ≠ 0 →
      (∀ q, own.bytes (c :: h) q ↔ own.bytes h q ∨ own.Block h (arg 64 c.first r) q) ∧ ∀ p m, own.given (c :: h) p m ↔ own.given h p m ∧ p ≠ arg 64 c.first r)
  | .system (.moves r z al) =>
      (arg 64 c.back 0 = 0 ∧ own.Same h (c :: h) ∧ StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) c.first c.back ∧ ∀ q, own.Block h (arg 64 c.first r) q → (memory c.first q).isSome = true → memory c.back q = memory c.first q) ∨
      ((∃ m, own.New (c :: h) (fun q => own.bytes h q ∨ own.Block h (arg 64 c.first r) q) (fun p k => own.given h p k ∧ p ≠ arg 64 c.first r) c.back (arg 64 c.back 0) (z.of c.first) m al) ∧
        ∀ m, own.given h (arg 64 c.first r) m → ∀ i < min m (z.of c.first), (memory c.first (arg 64 c.first r + BitVec.ofNat 64 i)).isSome = true →
          memory c.back (arg 64 c.back 0 + BitVec.ofNat 64 i) = memory c.first (arg 64 c.first r + BitVec.ofNat 64 i))
  -- First the blocks that are gone become the library's, then the new ones come out of its memory, so the same address may come back. A block that MAY be gone and isn't has the same contents. What can still be used is said as after NULL from `realloc`.
  | .system (.told may align) =>
      c.dealt.gone.Nodup ∧ (∀ p ∈ c.dealt.gone, p ≠ 0#64 ∧ ∃ x ∈ may, x.address c.first = p) ∧
      (∃ bs, bs.map (fun b => (b.1, b.2.1)) = c.dealt.new ∧ own.NewAll (c :: h) (fun q => own.bytes h q ∨ ∃ p ∈ c.dealt.gone, own.Block h p q) (fun p k => own.given h p k ∧ p ∉ c.dealt.gone) c.back align bs) ∧
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ ∃ p ∈ c.dealt.gone, own.Block h p q) ∨ Claim.bytes own.errno 4 q) c.first c.back ∧
      ∀ x ∈ may, x.address c.first ∉ c.dealt.gone →
        ∀ q, own.Block h (x.address c.first) q → (memory c.first q).isSome = true → memory c.back q = memory c.first q
/-- What our function owes for the blocks in a call that begins in `v`. `free(NULL)` is allowed, and `realloc(NULL, n)`, which is `malloc(n)`. `realloc(p, 0)` is not: glibc then frees the block and answers NULL, which looks as if the block were still ours. -/
def Own.OwesBlock (own : Own) (h : History) (v : State) : Outside → Prop
  | .system (.takes r) => arg 64 v r = 0 ∨ own.Ours h (arg 64 v r)
  | .system (.moves r z _) => z.of v ≠ 0 ∧ (arg 64 v r = 0 ∨ own.Ours h (arg 64 v r))
  | .system (.told may _) => (∀ x ∈ may, x.address v = 0 ∨ own.Ours h (x.address v)) ∧ ((may.map (·.address v)).filter (· != 0)).Nodup
  | _ => True
/-- The bytes of the block that the call may take: they may change. -/
def Own.Taken (own : Own) (h : History) (v : State) : Outside → BitVec 64 → Prop
  | .system (.takes r), q | .system (.moves r _ _), q => arg 64 v r ≠ 0 ∧ own.Block h (arg 64 v r) q
  | .system (.told may _), q => ∃ x ∈ may, x.address v ≠ 0 ∧ own.Block h (x.address v) q
  | _, _ => False
/-- What stays of the access to memory. `quiet`: the page tables are the same. `system`: Linux may have changed them, and what was ours can still be used. -/
def Stays : Outside → (BitVec 64 → Prop) → State → State → Prop | .quiet, _, s, t => Walks (seeReset s) (seeReset t) | .system _, P, s, t => StaysFor P s t
open IsaWitness.Release.Export.KitMem (Untagged) in
/-- `atState`, with this sentence in the place of the page tables. The end is compared with the start, and a new page is there only at the end. -/
def atEnd (o : Outside) (P : BitVec 64 → Prop) (s : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes) (t : State) : Prop :=
  Stays o P s t ∧ t.regs.gpr = g ∧ t.regs.SP_EL0 = sp ∧ flagsMatch fl t ∧ ∀ q, Untagged q → IsaWitness.Std.Translate.el0ReadByte? (seeReset t) q = V q
/-- What two functions together may do, as far as system calls go; for the blocks see `Header.allocates`. -/
def Outside.join : Outside → Outside → Outside | .quiet, .quiet => .quiet | _, _ => .system .none
/-- Where an assumed function starts: at a distance from the load address (the function, or the stub through which the program calls it), or where a pointer leads.
`behindVar`: where the 8 bytes at this distance from the load address lead, as they stand at the start of the call: a pointer in a variable of the program, see `pointerInVars`. -/
inductive Entry | at_ (distance : Nat) | behind (pointer : Place) | behindVar (distance : Nat)  deriving DecidableEq
def Entry.start (base : BitVec 64) (s : State) : Entry → BitVec 64 | .at_ d => base + BitVec.ofNat 64 d | .behind p => p.address s | .behindVar d => number (memory s) (base + BitVec.ofNat 64 d) 8
def Entry.pointer : Entry → Bool | .at_ _ => false | .behind _ | .behindVar _ => true

/-- `errno` belongs to the library's memory, stands at a multiple of 4, and can be read and written. -/
def ErrnoGiven (own : Own) (h : History) (E : Env) (s : State) : (e : Bool) → Errno e → Prop
  | false, _ => True
  | true, x => own.errno ≠ 0 ∧ own.errno.toNat + 4 ≤ 2^55 ∧ own.errno.toNat % 4 = 0 ∧ (∀ i < 4, own.bytes h (own.errno + BitVec.ofNat 64 i)) ∧ Access.ReadGrant s own.errno 4 ∧ Access.WriteGrant E s own.errno 4 ∧ Errno.Holds (memory s) own.errno true x
/-- An own description, as for a function that is proved. `vars`: the variables of the program that it reads or changes; each stands in the caller's list, too. `library`: it may change the
library's memory. `floats`, `float`: arguments in v0, v1, ... and the result in v0, as widths. `fpcr`: it counts with floating point
though it has no such argument or result. In each of these cases it is owed FPCR = 0 and gives it back. -/
structure Described where
  blocks : List Block := []
  arrays : List ArrayArg := []
  nullable : List Nat := []
  coded : List CodedArg := []
  vars : List Variable := []
  library : Bool := false
  inputs : List RegBits := []
  floats : List Nat := []
  answer : Answer
  float : Option Nat := none
  fpcr : Bool := false
  /-- The description tells the value of `errno`: before the call, and after it. Without it nothing is said about `errno`; with `library` it may be anything afterwards. That a function leaves `errno` alone when it succeeds is
  an assumption about THIS library, for the C standard promises it for few functions. -/
  errno : Bool := false
  allowed : Seen floats → Held blocks arrays vars errno coded → Prop
  /-- THE AUTHOR SAYS that the blocks of this function belong to the same allocator as those of every other assumed function that deals with blocks, `free` for example. Nobody can see that from the outside; it is assumed. -/
  oneHeap : Bool := false
  /-- "OR IT DOES NOT COME BACK": the function may end the program, or never return, instead of answering. Then it is NOT assumed that a return comes, only that each one that comes is as described. The statement doesn't say for which calls it ends. Only for a function with system calls, for without them a helper that makes one
  would have no return at all in the sense of the claim, and nothing about it would be assumed. Still asked: `Fair`, an answer for every allowed call. For a function that never comes back write an exit instead. -/
  mayEnd : Bool := false
/-- A RELATION: the answers that are allowed. So a function that may answer NULL or a block, or that has a memory of its own, can be described. For a function that computes one answer: `exactly`. -/
abbrev Described.Model (d : Described) : Type := Seen d.floats → Held d.blocks d.arrays d.vars d.errno d.coded → Gives d.answer d.float d.blocks d.arrays d.vars d.errno → Prop
def exactly {α β γ : Type} (f : α → β → γ) : α → β → γ → Prop := fun a b c => c = f a b
def Described.usesFloat (d : Described) : Bool := d.fpcr || !d.floats.isEmpty || d.float.isSome
def Described.areas (d : Described) (base : BitVec 64) (v : State) (m : Held d.blocks d.arrays d.vars d.errno d.coded) : List Area :=
  Memory.areas v d.blocks m.blocks ++ arrayAreas v d.arrays m.arrays ++ codedAreas v d.coded m.coded ++ variableAreas base d.vars
/-- The described memory is there, and contains `m`. -/
def Described.Finds (d : Described) (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) (m : Held d.blocks d.arrays d.vars d.errno d.coded) : Prop :=
  All E v d.blocks m.blocks ∧ Supplies d.nullable E v d.arrays m.arrays ∧ CodedAll v d.coded m.coded ∧ VariablesGiven base E v d.vars m.vars ∧ ErrnoGiven own h E v d.errno m.errno ∧ d.allowed (seen d.floats v) m
/-- `contractOf`, with variables, d registers and the library's memory. All areas lie apart. `library`: our function calls something that may change the library's memory; then no area of ANY call lies in that memory. Whoever calls OWES all of `Owes`: it is proved at each call, never assumed. -/
def Described.contract (d : Described) (value : d.Model) (library : Bool) (base : BitVec 64) (own : Own) (h : History) : Library.Contract where
  Owes room E v := (∀ w ∈ d.inputs, w.ok v.regs.gpr) ∧ (d.usesFloat = true → v.regs.FPCR = 0#64) ∧ ∃ m, d.Finds base own h E v m ∧
    ApartAll [] (⟨true, below v room, room⟩ :: d.areas base v m) ∧
    (library = true → ∀ a ∈ (⟨true, below v room, room⟩ : Area) :: d.areas base v m, ∀ q, bytes a.start a.size q → ¬ own.bytes h q)
  Changes v q := (d.library = true ∧ own.bytes h q) ∨ ∃ E m, d.Finds base own h E v m ∧ ∃ a ∈ d.areas base v m, a.written = true ∧ bytes a.start a.size q
  Gives v t := (d.usesFloat = true → t.regs.FPCR = 0#64) ∧ ∀ E m, d.Finds base own h E v m → ∃ out, value (seen d.floats v) m out ∧
    d.answer.Holds v t.regs.gpr out.result (lengths d.arrays m.arrays) ∧ FloatResult.Holds t _ out.float ∧ out.left.Holds base own.errno v (memory t) m

/-- The model of a function that deals with blocks by its own description: which answers are allowed, `fresh` in them (ALL new blocks that it hands to our function), and the addresses of our blocks that are gone. -/
abbrev Described.Dealing (d : Described) : Type := Seen d.floats → Held d.blocks d.arrays d.vars d.errno d.coded → Gives d.answer d.float d.blocks d.arrays d.vars d.errno → List (BitVec 64) → Prop
/-- An answer that the model allows and that the state `t` and the record `r` show. ONE answer for registers, memory, new blocks and lost ones. -/
def Described.Deals (d : Described) (value : d.Dealing) (base : BitVec 64) (own : Own) (h : History) (v t : State) (r : Dealt) : Prop :=
  ∀ E m, d.Finds base own h E v m → ∃ out, value (seen d.floats v) m out r.gone ∧ r.new = out.fresh.map (fun f => (f.at_, f.bytes.length)) ∧
    (∀ f ∈ out.fresh, ∀ (i : Nat) (b : BitVec 8), f.bytes[i]? = some (some b) → memory t (f.at_ + BitVec.ofNat 64 i) = some b) ∧
    d.answer.Holds v t.regs.gpr out.result (lengths d.arrays m.arrays) ∧ FloatResult.Holds t _ out.float ∧ out.left.Holds base own.errno v (memory t) m
/-- `contract`, for such a function. It owes one thing more: no area that the function WRITES lies in a block that it may take back. So the old contents of a buffer can be read by the description, and nothing is said about them after the block is gone. -/
def Described.dealing (d : Described) (value : d.Dealing) (may : List Place) (library : Bool) (base : BitVec 64) (own : Own) (h : History) : Library.Contract :=
  let c := d.contract (fun x m out => ∃ gone, value x m out gone) library base own h
  { Owes := fun room E v => c.Owes room E v ∧ ∀ m, d.Finds base own h E v m → ∀ a ∈ d.areas base v m, a.written = true → ∀ q, bytes a.start a.size q → ∀ x ∈ may, ¬ own.Block h (x.address v) q
    Changes := c.Changes, Gives := c.Gives }

/-- THE LIST of the C library functions with a reviewed contract (LibraryC.lean). A header names one of them; nobody can write a name beside another contract. -/
inductive Known | strlen | strcmp | strchr | memcmp | memmove | memcpy | memset | errnoLocation | malloc | calloc | realloc | reallocarray | free
  /-- An allocator of the program's own: what it `does` with blocks, and if a new block holds `zeros`. ALL of it is ASSUMED, as for malloc, but here no standard stands behind it. It is also assumed that a call changes no memory that our function can see, except for its own stack, `errno` and the blocks. Many allocators break this: they keep their place in a struct that the caller passes. If the header names that struct, the assumption is false. -/
  /- `mayEnd`: IT NEVER ANSWERS NULL, AND IT MAY NOT COME BACK, as `xmalloc`. One word for both, so nobody can assume the first alone. -/
  | allocator (does : Blocks) (zeros : Bool) (mayEnd : Bool := false) deriving DecidableEq

def Size.arguments : Size → Nat
  | .reg r _ => r + 1
  | .times r q _ _ => max r q + 1
def Blocks.arguments : Blocks → Nat
  | .none => 0
  | .takes p => p + 1
  | .gives z _ => z.arguments
  | .moves p z _ => max (p + 1) z.arguments
  | .told .. => 0

def Size.validReg (r w : Nat) (pointer : Option Nat) : Bool :=
  decide (r < 8) && (w == 32 || w == 64) && pointer != some r
def Size.sound (pointer : Option Nat) : Size → Bool
  | .reg r w => validReg r w pointer
  | .times r q w u => validReg r w pointer && validReg q u pointer && r != q
def Align.sound : Align → Bool
  | .c => false
  | .every a => [1,2,4,8,16].contains a
def Known.sound : Known → Bool
  | .allocator (.gives z al) _ _ => al.sound && z.sound none
  | .allocator (.moves p z al) zeros _ => al.sound && decide (p < 8) && z.sound (some p) && !zeros
  | .allocator .. => false
  | _ => true

/-- What each does with blocks: fixed by its name, not chosen by the author. -/
def Known.blocks : Known → Blocks | .malloc => .gives (.reg 0) | .calloc => .gives (.times 0 1) | .realloc => .moves 0 (.reg 1) | .reallocarray => .moves 0 (.times 1 2) | .free => .takes 0 | .allocator b _ _ => b | _ => .none
/-- For the five that deal with blocks, almost everything stands in `Own.GoesOn` and `Own.OwesBlock`. Here: only the library's memory changes (and the block, see `Assumption.contract`), and `calloc` gives zeros. `reallocarray` is `realloc` with x1 times x2 bytes, as a number without a limit: if it is larger than any block can be, only NULL is left (`reallocarray_too_large` in LibraryHeap.lean). -/
def Blocks.amount : Blocks → Size
  | .gives z _ | .moves _ z _ => z
  | _ => .reg 0
def Known.contract (own : Own) (h : History) : Known → Library.Contract
  | .strlen => Library.C.strlen (own.bytes h) | .strcmp => Library.C.strcmp (own.bytes h) | .strchr => Library.C.strchr (own.bytes h) | .memcmp => Library.C.memcmp (own.bytes h)
  | .memmove => Library.C.memmove (own.bytes h) | .memcpy => Library.C.memcpy (own.bytes h) | .memset => Library.C.memset (own.bytes h) | .errnoLocation => Library.C.errnoLocation (own.bytes h) own.errno
  | .malloc | .realloc | .reallocarray | .free => ⟨fun _ _ _ => True, fun _ => own.bytes h, fun _ _ => True⟩
  | .allocator b zeros false => ⟨fun _ _ v => b.amount.of v ≠ 0 ∧ b.amount.fits v,
      fun _ => own.bytes h, fun v t => zeros = true →
        arg 64 t 0 = 0 ∨ ∀ i < b.amount.of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8⟩
  -- The same, and not NULL.
  | .allocator b zeros true => ⟨fun _ _ v => b.amount.of v ≠ 0 ∧ b.amount.fits v,
      fun _ => own.bytes h, fun v t => arg 64 t 0 ≠ 0 ∧ (zeros = true → ∀ i < b.amount.of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8)⟩
  | .calloc => ⟨fun _ _ _ => True, fun _ => own.bytes h, fun v t => arg 64 t 0 = 0 ∨ ∀ i < (Size.times 0 1).of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8⟩
/-- How many of x0, x1, ... are its arguments. -/
def Known.arguments : Known → Nat | .allocator b _ _ => b.arguments | .strlen | .malloc | .free => 1 | .strcmp | .strchr | .calloc | .realloc => 2 | .errnoLocation => 0 | .memcmp | .memmove | .memcpy | .memset | .reallocarray => 3
/-- What the list of calls tells of a call: for each function a type of its own. Today the numbers in x0, x1, ... (`none`: the claim does not tell it, for example the address of a local). ROOM: for a function that prints or opens a file the TEXT, as
it stood at the call. -/
def Known.Words : Known → Type := fun _ => List (Option (BitVec 64))
def Known.Asks (v : State) (f : Known) (ws : f.Words) : Prop :=
  List.length (α := Option (BitVec 64)) ws = f.arguments ∧ ∀ (r : Nat) (x : BitVec 64), (show List (Option (BitVec 64)) from ws)[r]? = some (some x) → Claim.arg 64 v r = x
/-- What is assumed: a contract from the list, or an own description. -/
inductive Says | library (name : Known) | described (d : Described) | dealing (d : Described) (may : List Place)
def Says.Model : Says → Type | .library .. => Unit | .described d => d.Model | .dealing d _ => d.Dealing
def Says.contract (library : Bool) (base : BitVec 64) (own : Own) (h : History) : (w : Says) → w.Model → Library.Contract
  | .library f, _ => f.contract own h
  | .described d, m => d.contract m library base own h
  | .dealing d may, m => d.dealing m may library base own h
/-- The record fits what the model says. Nothing to say for the others: their record is empty (`Returns`). -/
def Says.Fits (base : BitVec 64) (own : Own) (h : History) (v t : State) (r : Dealt) : (w : Says) → w.Model → Prop
  | .dealing d _, m => d.Deals m base own h v t r | _, _ => True
def Says.described? : Says → Bool | .library .. => false | .described _ | .dealing .. => true
def Says.library? : Says → Bool | .library .. => true | .described d | .dealing d _ => d.library
def Says.usesFloat : Says → Bool | .library .. => false | .described d | .dealing d _ => d.usesFloat
/-- "Or it does not come back", see `Described.mayEnd` and `Known.allocator`. The functions of the C library's list have no such word. -/
def Says.mayEnd : Says → Bool | .library (.allocator _ _ e) => e | .library _ => false | .described d | .dealing d _ => d.mayEnd
/-- The same contents where the function READS. What stands in memory that it only fills is not known. -/
def SameBlocks : (bs : List Block) → Ins bs → Ins bs → Prop
  | [], _, _ => True | b :: bs, x, y => (match b.use.reads with | true => x.1 = y.1 | false => (OrNull.option b.null x.1).isSome = (OrNull.option b.null y.1).isSome) ∧ SameBlocks bs x.2 y.2
def SameArrays : (as_ : List ArrayArg) → Rows as_ → Rows as_ → Prop
  | [], _, _ => True | a :: more, x, y => (match a.use.reads with | true => x.1 = y.1 | false => x.1.length = y.1.length) ∧ SameArrays more x.2 y.2
/-- What a listed call says of its arguments: for the C library see `Known.Words`; otherwise the numbers that the description names (`inputs`), the d registers, and the
contents of the described memory AT THAT MOMENT, not only pointers; of memory that is only filled no contents, see `SameBlocks`. -/
def Says.Words : Says → Type | .library f => f.Words | .described d | .dealing d _ => List Nat × Floats d.floats × Held d.blocks d.arrays d.vars d.errno d.coded
def Says.Asks (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) : (w : Says) → w.Words → Prop
  | .library f, ws => f.Asks v ws
  | .described d, ws | .dealing d _, ws => ws.1 = d.inputs.map (fun w => ((Claim.reg 64 v.regs.gpr w.reg).extractLsb' w.low w.bits).toNat) ∧ ws.2.1 = floatsOf v 0 d.floats ∧
      ∃ m, d.Finds base own h E v m ∧ SameBlocks d.blocks m.blocks ws.2.2.blocks ∧ SameArrays d.arrays m.arrays ws.2.2.arrays ∧ m.vars = ws.2.2.vars ∧ m.errno = ws.2.2.errno ∧ m.coded = ws.2.2.coded

/-- How we reach an assumed function: by a call; by a jump with which our function ends (`last`: x30 is our own return address); or by a jump with which a KNOWN function ends that we have called (`inner`: a jump by its step, a call by its
return, for x30 leads back into known code). -/
inductive How | call | inner | last  deriving DecidableEq
def How.jump : How → Bool | .call => false | _ => true
/-- Where memory begins that a called function LENDS. IT WAS THERE ALREADY BEFORE OUR FUNCTION WAS CALLED, AND IT IS NO BLOCK THAT OUR FUNCTION HAS GIVEN AWAY; only the called function knows where it is. `result`: at the address in x0 when it comes back, plus one number, minus the other; x0 = 0 lends nothing.
`behind j o`: where the pointer leads that stands at byte `o` of lent memory number `j` of the same answer; if that pointer is 0, or number `j` is not there, nothing. -/
inductive LentAt | result (plus : Nat := 0) (minus : Nat := 0) | behind (j o : Nat)  deriving DecidableEq
/-- `size` bytes from there on, at a multiple of `align`. ONLY TO BE READ. What stands in them the description does not say: the model reads it in the reply of a listed call (`Reply.lent`). -/
structure Lend where (at_ : LentAt) (size : Nat) (align : Nat := 1)  deriving DecidableEq
/-- One assumed function. `inner`: the places of jumps with which a known function ends that we have called. `calls`, `jumps`: the places in the program where it is called (`BL`, `BLR`), and where our function ends with a jump to it (`B`, `BR`), as distances from the load address.
`keeps`: registers that this function leaves alone beyond the calling convention, given by the author. -/
structure Assumption where
  entry : Entry
  room : Nat
  calls : List Nat
  jumps : List Nat := []
  inner : List Nat := []
  keeps : List Nat := []
  outside : Outside := .quiet
  says : Says
  /-- Memory that it lends with its answer, see `Lend`. -/
  lends : List Lend := []
/-- Address and size of everything lent, in the order of `lends`, for an answer `x0` and the memory `V` at the return. `none`: this one is not there. `done`: the addresses of those before. -/
def lentFrom (V : Bytes) (x0 : BitVec 64) : (done : List (Option (BitVec 64))) → List Lend → List (Option (BitVec 64) × Nat)
  | _, [] => []
  | done, l :: more =>
    let p := match l.at_ with
      | .result plus minus => if x0 = 0 then none else some (x0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus)
      | .behind j o => match done.getD j none with
        | none => none
        | some q => if number V (q + BitVec.ofNat 64 o) 8 = 0 then none else some (number V (q + BitVec.ofNat 64 o) 8)
    (p, l.size) :: lentFrom V x0 (done ++ [p]) more
/-- What was lent at a return in `t`: what is there, each with its address, size and alignment. -/
def Assumption.lent (a : Assumption) (t : State) : List (BitVec 64 × Nat × Nat) := (a.lends.zip (lentFrom (memory t) (arg 64 t 0) [] a.lends)).filterMap fun (l, p, n) => p.map fun p => (p, n, l.align)
/-- What is ASSUMED of one piece of lent memory (address, size, alignment) when the call comes back, `h` with this call. `writes`: the bytes that our own function may write at that moment, and all bytes of the blocks that are ours.
It is not at address 0. It can be read. It lies apart from all that our function may write, its stack too, and from the library's memory. It may share bytes with memory that is only read, and with other lent memory: two calls may lend the same thing.
THE LIBRARY'S MEMORY holds, from the start, every address that the library may ever hand out. So a thing that is MADE DURING THIS RUN is not meant: for a function that finds or makes something, or fills a cache, this assumption is false in exactly those calls, and the claim says nothing about them.
NOT assumed here: that it stays as it is. That follows from what is assumed of each later call: it changes only what its own description names. So if a later call frees or changes it and its description is silent, THAT description is false; `check` names these calls. -/
structure LentWell (own : Own) (h : History) (writes : BitVec 64 → Prop) (t : State) (b : BitVec 64 × Nat × Nat) : Prop where
  some : b.1 ≠ 0
  low : b.1.toNat + b.2.1 ≤ 2^55
  aligned : b.1.toNat % b.2.2 = 0
  read : Access.ReadGrant t b.1 b.2.1
  apart : ∀ q, bytes b.1 b.2.1 q → ¬ own.bytes h q ∧ ¬ writes q
def Assumption.places (a : Assumption) : How → List Nat | .call => a.calls | .inner => a.inner | .last => a.jumps
def Assumption.everywhere (a : Assumption) : List Nat := a.calls ++ a.inner ++ a.jumps
def Models : List Assumption → Type | [] => Unit | a :: more => a.says.Model × Models more
def Each (P : (a : Assumption) → a.says.Model → Prop) : (l : List Assumption) → Models l → Prop | [], _ => True | a :: more, m => P a m.1 ∧ Each P more m.2
/-- As `Each`, with the number of the assumption. -/
def EachFrom (P : Nat → (a : Assumption) → a.says.Model → Prop) : Nat → (l : List Assumption) → Models l → Prop | _, [], _ => True | k, a :: more, m => P k a m.1 ∧ EachFrom P (k + 1) more m.2
def Nth (P : (a : Assumption) → a.says.Model → Prop) : (l : List Assumption) → Models l → Nat → Prop
  | [], _, _ => False | a :: _, m, 0 => P a m.1 | _ :: more, m, k + 1 => Nth P more m.2 k

/-- What an assumption has to know of our function. `signs`: it signs its return address. `library`: some called function may change the library's memory. `outside`: what all called functions together may do, for other calls lie on the way to this one. `allocates`: some called function deals with blocks. `lands`: the places of our own code where a register jump may land, see `PagesStay`. `threadKept`: see `ThreadStays`. -/
structure Caller where (signs : Bool) (vectors : Vectors) (library : Bool) (outside : Outside) (allocates : Bool) (lands : List Nat) (threadKept : Bool := false)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary in
/-- ASSUMED of a called function, where the header says `threadKept`: the thread register is the same at the return, and if programs could read it at the call, they still can. `rest`: the other promises. -/
def ThreadStays (kept : Bool) (v t : State) (rest : Prop) : Prop := match kept with
  | false => rest
  | true => rest ∧ ArmFull.Register.TPIDR_EL0.get t.regs = ArmFull.Register.TPIDR_EL0.get v.regs ∧ (Step.FgtTpidrOff (seeReset v).regs → Step.FgtTpidrOff (seeReset t).regs)
/-- ASSUMED of a called function that may make system calls: of the places in `lands`, each whose page was not guarded (BTI) at the call is not guarded at the return. Nothing is said about other pages, nor about a page that was guarded. Of a function without system calls it is not assumed: its page tables stay (`Library.Back`).
The guard is set by somebody who asks Linux for it, with PROT_BTI for a page of OUR code. `= some false` also says that the page is there and may be executed; at a return into our code `Kept` promises that already, by `At`. `rest`: the other promises. -/
def PagesStay (o : Outside) (base : BitVec 64) (lands : List Nat) (v t : State) (rest : Prop) : Prop := match lands, o with
  | [], _ | _, .quiet => rest
  | ds, .system _ => rest ∧ ∀ d ∈ ds, UserView.el0FetchGuarded? (seeReset v) (base + BitVec.ofNat 64 d) = some false → UserView.el0FetchGuarded? (seeReset t) (base + BitVec.ofNat 64 d) = some false
/-- The contract, with the registers in `keeps`, and with what a caller that works with vector registers needs besides: they stay usable, and with `float` FPCR stays as it is.
`Library.Back` says none of this. Besides, for blocks: what our function owes, and that the block in the call may change. -/
def Assumption.contract (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (h : History) : Library.Contract :=
  let c := a.says.contract us.library base own h value
  { Owes := fun room E v => c.Owes room E v ∧ own.OwesBlock h v a.outside
    Changes := fun v q => c.Changes v q ∨ own.Taken h v a.outside q
    Gives := fun v t => c.Gives v t ∧ (∀ r ∈ a.keeps, ∀ h : r < 31, t.regs.gpr[r] = v.regs.gpr[r]) ∧
      PagesStay a.outside base us.lands v t (ThreadStays us.threadKept v t (match us.vectors with | .kept => True | w => (Simd.Enabled v → Simd.Enabled t) ∧ (w.Control v → w.Control t))) }

/-- The first state in the called function. -/
def There (E : Env) : Entry → (jump : Bool) → (target : BitVec 64) → State → Prop
  | .at_ _, _, target, v => At E target v
  | .behind _, false, target, v | .behindVar _, false, target, v => Through.Landed E target v
  | .behind _, true, target, v | .behindVar _, true, target, v => Through.LandedByJump E target v
/-- The step into the called function: `BL`, `BLR`, or as the last step `B`, `BR`. -/
def Goes (E : Env) : Entry → (jump : Bool) → (target : BitVec 64) → State → State → Prop
  | .at_ _, false, target, u, v => Library.Calls E target u v
  | .behind _, false, target, u, v | .behindVar _, false, target, u, v => Through.Calls E target u v
  | .at_ _, true, target, u, v => Run E 1 u v ∧ At E target v ∧ v.regs.gpr = u.regs.gpr
  | .behind _, true, target, u, v | .behindVar _, true, target, u, v => Through.Jumps E target u v
/-- No library, and no call that comes back. -/
def Own.none : Own := ⟨fun _ _ => False, 0, fun _ _ _ => False, fun _ => False, fun _ _ _ _ => False⟩
/-- `t` is a return of the call that began in `v`. `quiet`: the first one on its way, over user instructions. `system`: one that `own.comes` allows. -/
def Returns (o : Outside) (E : Env) (v t : State) (r : Dealt) (own : Own) (h : History) : Prop := match o with
  | .quiet => (Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ ∃ n, Library.Way (Library.Until E v) n v t) ∧ r = .none
  | .system b => Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ own.comes h v t r ∧ match b with | .told .. => True | _ => r = .none
/-- What the run has to know of an assumed function. -/
structure Far where (own : Own) (outside : Outside) (entry : Entry) (target : BitVec 64) (places : How → List (BitVec 64)) (mayEnd : Bool)

/-- THE WAY OF OUR FUNCTION from its start `s` to a state, with the calls that came back on it. `on`: user instructions, not past our own return. `back`: one whole call to an assumed function, `quiet` or not, over which the history grows by this call.
ONE RUN, ONE HISTORY: as soon as a header has an allocator, `on` can't go into an assumed function; otherwise a `free` that makes no system call could be walked through as plain instructions, and the history would not know of it. Without an allocator the
library's memory is the same for every history, so there it doesn't matter.
`Inside`: the state stands at the first instruction of an assumed function or, where one of them deals with blocks, of an exit (`Header.fars`). -/
def Inside (fars : List Far) (x : State) : Prop := fars.any (·.outside.allocates) = true ∧ ∃ f ∈ fars, x.regs._PC = f.target
inductive Passed (fars : List Far) (E : Env) (s : State) : History → State → Prop
  | start : Passed fars E s [] s
  | on {h : History} {n : Nat} {a b : State} : Passed fars E s h a → Library.Way (fun x => Library.Home E s x ∨ Inside fars x) n a b → Passed fars E s h b
  | back {h : History} {k : Nat} {f : Far} {how : How} {u v t : State} {r : Dealt} : Passed fars E s h u → fars[k]? = some f → how ≠ .last → u.regs._PC ∈ f.places how → Goes E f.entry how.jump f.target u v →
      Returns f.outside E v t r f.own h → Passed fars E s (⟨k, v, t, r⟩ :: h) t
/-- Our function really comes to this place, after the calls `h`, without having returned before, and goes into the called function. -/
def Comes (o : Outside) (fars : List Far) (own : Own) (E : Env) (s : State) (e : Entry) (how : How) (pc target : BitVec 64) (h : History) (v : State) : Prop :=
  ∃ u, Passed fars E s h u ∧ At E pc u ∧ Goes E e how.jump target u v ∧ Stays o own.leaves s v

/-- What our function owes besides the contract, and proves. `home`: at a call, and at an inner jump, x30 leads back into known code. At the last jump x30 is our own return address again and the stack pointer is that of our entry, so the
return of the called function is ours; the words of a call can never hold there, for no known code stands at `E.ret`. -/
structure Owed (E : Env) (s : State) (e : Entry) (how : How) (target : BitVec 64) (room : Nat) (v : State) : Prop where
  there : There E e how.jump target v
  home : match how with | .last => v.regs.gpr[30] = E.ret ∧ v.regs.SP_EL0 = s.regs.SP_EL0 | _ => ∃ w, E.code v.regs.gpr[30] w
  stack : ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 room) room
  aligned : v.regs.SP_EL0.toNat % 16 = 0
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf) in
open IsaWitness.Release.Export.KitMem (Untagged) in
/-- `Library.Back` for a call with system calls. NOT said: that the page tables or any access rights are the same, only that what we could use we still can; what stands in memory that could not be read at the call. -/
structure BackSystem (c : Library.Contract) (E : Env) (room : Nat) (v t : State) (own : Own) (h : History) (o : Outside) : Prop where
  stays : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v o q) ∨ Claim.bytes own.errno 4 q) v t
  sp : t.regs.SP_EL0 = v.regs.SP_EL0
  saved : ∀ j (h : j < 31), 19 ≤ j → j ≠ 30 → t.regs.gpr[j] = v.regs.gpr[j]
  float : Library.LowFloats v t
  same : ∀ q, Untagged q → (memory v q).isSome = true → ¬ c.Changes v q → ¬ Library.Stack room v q → memory t q = memory v q
  gives : c.Gives v t
/-- What holds at a return: the calling convention and the contract. `signs`: our function checks its signed return address after the call, so the signing key and its settings must still be there. A user program can't write
these registers, and there is no system call; but of a function that nobody knows it has to be ASSUMED. At the last jump our own check is already over. With `system`: `BackSystem`, and of `SameKey` only the key, its switches, features and
traps (`kernelLocs`), for Linux may give the process another address-space number in TTBR0_EL1. -/
def Kept (o : Outside) (signs : Bool) (how : How) (c : Library.Contract) (E : Env) (room : Nat) (v t : State) (own : Own) (h : History) : Prop := match o, how with
  | .quiet, .last => Through.BackHome c E room v t | .quiet, _ => Library.Back c E room v t ∧ (signs = true → Pac.SameKey v t)
  | .system b, .last => BackSystem c E room v t own h (.system b) | .system b, _ => At E v.regs.gpr[30] t ∧ BackSystem c E room v t own h (.system b) ∧ (signs = true → IsaWitness.Std.Agree Pac.kernelLocs (seeReset v).regs (seeReset t).regs)
/-- AT LEAST ONE return comes, and EACH return that can come is as the contract says. -/
def Behaves (o : Outside) (signs : Bool) (how : How) (c : Library.Contract) (E : Env) (room : Nat) (v : State) (own : Own) (h : History) : Prop := (∃ t r, Returns o E v t r own h) ∧ ∀ t r, Returns o E v t r own h → Kept o signs how c E room v t own h
/-- What is assumed of the returns. With the word "or it does not come back" only the second half of `Behaves`: EACH return that comes is as the contract says, but none need come. -/
def Answers (mayEnd : Bool) (o : Outside) (signs : Bool) (how : How) (c : Library.Contract) (E : Env) (room : Nat) (v : State) (own : Own) (h : History) : Prop := match mayEnd with
  | false => Behaves o signs how c E room v own h | true => ∀ t r, Returns o E v t r own h → Kept o signs how c E room v t own h

/-- THE ASSUMPTION about one function, for the call of our function that begins in `s`: if there is an address (a pointer can be NULL), there stands code, behind a pointer it is not ours, and every call or jump that our
function really makes, and for which it has supplied what the contract asks, goes as the contract says, and the library's memory goes on as `GoesOn` says. `k`: its number. With an allocator in the header our function owes one thing more: what the called function may change
is the library's, the block in the call, or in `touch h`, the bytes that our own steps may touch at that moment. Otherwise a `memcpy` could write behind the end of a block, over the notes of the allocator, and nobody would notice. -/
def Assumption.Holds (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (E : Env) (s : State) (fs : List Code) (fars : List Far) (touch : History → BitVec 64 → Prop) (k : Nat) : Prop :=
  let target := a.entry.start base s
  target ≠ 0#64 → (∃ i, E.code target i) ∧ (a.entry.pointer = true → Through.Apart target fs) ∧
    ∀ how, ∀ d ∈ a.places how, ∀ h v, Comes us.outside fars own E s a.entry how (base + BitVec.ofNat 64 d) target h v → Owed E s a.entry how target a.room v →
      (a.contract value us base own h).Owes a.room E v → (us.allocates = true → ∀ q, (a.contract value us base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q) →
        Answers a.says.mayEnd a.outside us.signs how (a.contract value us base own h) E a.room v own h ∧ ∀ t r, Returns a.outside E v t r own h → own.GoesOn h ⟨k, v, t, r⟩ a.outside ∧ a.says.Fits base own h v t r value

/-- THE GUARD of everything that is assumed of an assumed function: `then_` is said only of a call that our function really makes (`Comes`), at which it has supplied what the contract asks (`Owed`, `Owes`), and, with an allocator in the header, where the called function may change nothing but the library's memory, the block in the call, or bytes in `touch h`. -/
abbrev Assumption.Made (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (E : Env) (s : State) (fars : List Far) (touch : History → BitVec 64 → Prop) (how : How) (d : Nat) (h : History) (v : State) (then_ : Prop) : Prop :=
  Comes us.outside fars own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v → Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract value us base own h).Owes a.room E v → (us.allocates = true → ∀ q, (a.contract value us base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q) → then_
/-- `Holds`, and for a function that lends memory: after each return of a call as above, all that it lends is as `LentWell` says. Without `lends` it is `Holds` itself. -/
def Assumption.HoldsLent (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (E : Env) (s : State) (fs : List Code) (fars : List Far) (touch writes : History → BitVec 64 → Prop) (k : Nat) : Prop :=
  match a.lends with
  | [] => a.Holds value us base own E s fs fars touch k
  | _ :: _ => a.Holds value us base own E s fs fars touch k ∧ (a.entry.start base s ≠ 0#64 → ∀ how, ∀ d ∈ a.places how, ∀ h v, a.Made value us base own E s fars touch how d h v
      (∀ t r, Returns a.outside E v t r own h → ∀ b ∈ a.lent t, LentWell own (⟨k, v, t, r⟩ :: h) (writes (⟨k, v, t, r⟩ :: h)) t b))

/-! ## 4. The header: everything about the function but its model -/
/-- A place where the function may leave for good (`abort`, `exit`). What stands there Lean doesn't know. -/
structure Exit where (distance : Nat) (said : Answer)
def Exit.start (base : BitVec 64) (e : Exit) : BitVec 64 := base + BitVec.ofNat 64 e.distance

/-- Every field with `:=` can be left out. -/
structure Header where
  code : BitVec 64 → Code
  reaches : BitVec 64 → List Code := fun _ => []
  blocks : List Block := []
  arrays : List ArrayArg := []
  /-- Texts that may be NULL, by position in `arrays`. -/
  nullable : List Nat := []
  /-- Bytes whose number is read out of the bytes themselves. -/
  coded : List CodedArg := []
  inputs : List RegBits := []
  meet : List (Nat × Nat × Meet) := []
  free18 : Bool := false
  kept : Nat
  answer : Answer
  results : List RegBits := []
  /-- The function or one that it calls signs its return address. -/
  signs : Bool := false
  /-- Tables of the program file. -/
  data : List Constant := []
  /-- Places of 8 bytes in the loader's table that hold the address of a function of the same file: (distance of the place, distance of the function). -/
  links : List (Nat × Nat) := []
  /-- Pointers that hold the address of something in the same file at the call: (where the pointer stands, distance from the load address). -/
  points : List (Place × Nat) := []
  /-- Places of our own code whose page is ASSUMED not to be guarded, see `Header.landing`: their distances from the load address. Needed where a jump or call through a register (`br`, `blr`) lands in own code. A landing at a place that is not
  named here can't be proved; the list doesn't say that a run comes to each of them.
  With such places the theorems about interrupted runs don't apply, and the number of steps can't be named. -/
  lands : List Nat := []
  vars : List Variable := []
  /-- Arrays of structs, with texts behind their fields if wanted (WorksStructs.lean). A described function has none: whoever calls one that gets such an array needs a field there, too. -/
  structs : List StructArray := []
  /-- Lists linked by pointers (WorksLists.lean). `nodes`: results that are the address of a node: a register, and the number of the list. A described function has neither. -/
  lists : List ListArg := []
  nodes : List (Nat × Nat) := []
  /-- The stack guard: the distance of the slot, a place of the file that holds the guard's address. -/
  guard : Option Nat := none
  vectors : Vectors := .kept
  /-- Our own function reads or writes `errno`. Then the model gets its value and gives the new one. Without it, `errno` belongs to the library and is not told. -/
  errno : Bool := false
  assumed : List Assumption := []
  /-- THE LIST OF CALLS: the assumptions (by number) whose calls the claim tells, with arguments and order. A function that is assumed and not listed must be named by `check`. -/
  listed : List Nat := []
  exits : List Exit := []
  /-- Loads and stores for which the listing states 1 instead of the full alignment, each named: `(k, i)` is instruction `i` of function `k`, 0 our own, 1 the first of `reaches`. The claim doesn't ask
  for an alignment because of these instructions. What `blocks` and `arrays` ask of their addresses stays. If one of the two lists has an entry, all such instructions of all these functions must be named, also beside `coded`: see `alignedBoth`. -/
  unalignedLoads : List (Nat × Nat) := []
  unalignedStores : List (Nat × Nat) := []
  /-- Places of 8 bytes in the loader's table that the loader fills only when the function behind them is called for the first time (a file linked without `-z now`): their distances. They count as memory of the library, see `Header.fills`,
  so the assumption about such a function covers the loader's own code at the first call, too. A place that already holds the address of a function of the same file belongs into `links`, not here. -/
  slots : List Nat := []
  /-- Numbers in `exits`: each of these ends is a BRK of our own code. The run ends AT it, before it is carried out. What happens from there on is no part of the claim. -/
  traps : List Nat := []
  /-- Those of `traps` at which the claim does not say what stands in the memory that it names. -/
  untold : List Nat := []
  /-- Our function needs the thread register again after a call: then it is ASSUMED of each assumed function that it leaves it as it is, see `ThreadStays`. -/
  threadKept : Bool := false
variable (H : Header)
/-- Does an assumed function perhaps change the memory of the C library? Computed, not chosen. -/
def Header.library : Bool := H.assumed.any (·.says.library?)

def Header.outside : Outside := (H.assumed.map (·.outside)).foldr Outside.join .quiet
/-- May a called function make a system call? -/
def Header.enters : Bool := H.outside != .quiet
/-- With a `.told` function beside another one that deals with blocks, each of them that the author describes must say `oneHeap`: the claim knows only one heap, so a block of the one may go back to the other. -/
def Says.sameHeap : Says → Bool | .library .. => true | .described d | .dealing d _ => d.oneHeap
def Outside.isTold : Outside → Bool | .system (.told ..) => true | _ => false
def Header.heapSaid : Bool := let l := H.assumed.filter (·.outside.allocates); l.length ≤ 1 || !l.any (·.outside.isTold) || l.all (·.says.sameHeap)
/-- Does a called function deal with blocks of memory? -/
def Header.allocates : Bool := H.assumed.any (·.outside.allocates)
def Header.caller : Caller := ⟨H.signs, H.vectors, H.library, H.outside, H.allocates, H.lands, H.threadKept⟩
/-- Is one of the blocks a variable of the thread? Computed, not chosen. -/
def Header.threads : Bool := H.blocks.any fun b => b.place.hasThread
/-- Is the run stated in pieces (`Sure`) also without an assumed function or a landing? With exits; and with a variable of the thread, for the read of the thread register stands in no `Recorded`. -/
def Header.inPieces : Bool := !H.exits.isEmpty || H.threads
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary in
/-- PREMISE, only with a variable of the thread: the system lets programs read the thread register. `rest`: the other premises. -/
def Header.threadReadable (s : State) (rest : Prop) : Prop := match H.threads with
  | false => rest
  | true => rest ∧ Step.FgtTpidrOff (seeReset s).regs
/-- The blocks (address, size) that the caller hands over: they came from the allocator, and our function may give them back. Start and size are computed by the model. Without an allocator there is none. -/
def Header.handed (bs : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := match H.allocates with | true => bs | false => []
/-- NEW PREMISE of version 8, only where a register jump lands: the page of this instruction is not guarded. Linux guards a page of code only if the program file asks for it (its BTI mark). On a guarded page only a landing instruction may stand
there; this claim says nothing about such a call, also if one does. This is about the start of the call. Of each called function that may make system calls it is assumed that it leaves these pages so: `PagesStay`. -/
def Header.landing (base : BitVec 64) (s : State) : Prop := ∀ d ∈ H.lands, UserView.el0FetchGuarded? (seeReset s) (base + BitVec.ofNat 64 d) = some false
/-- With `slots`: besides `rest`, each byte of these places belongs to the library's memory, at the start and after all calls. So nothing of ours shares a byte with them (`AwayOr`), and no allocator hands out a block that holds one. Without `slots` this is `rest` itself. -/
def Header.fills (base : BitVec 64) (own : Own) (rest : Prop) : Prop := match H.slots with
  | [] => rest
  | ds => rest ∧ ∀ h, ∀ d ∈ ds, ∀ i < 8, own.bytes h (base + BitVec.ofNat 64 d + BitVec.ofNat 64 i)
/-- The premise about `slots` alone, and the rest beside it. -/
theorem Header.fills_iff (base : BitVec 64) (own : Own) (rest : Prop) : H.fills base own rest ↔ rest ∧ H.fills base own True := by
  unfold Header.fills
  split <;> simp
/-- Does it end with a jump into another function? Then nobody gives back x30: the calling convention doesn't promise it. -/
def Header.endsByJump : Bool := H.assumed.any fun a => !a.jumps.isEmpty
/-- All tables: those of the file, and the places that the loader has filled. -/
def Header.tables (base : BitVec 64) : List Constant := H.links.map (fun l => ⟨l.1, bytes8 (base + BitVec.ofNat 64 l.2)⟩) ++ H.data

abbrev Header.Held : Type := Joint.Held H.blocks H.arrays H.vars H.errno H.coded H.structs H.lists
abbrev Header.Left : Type := Joint.Left H.blocks H.arrays H.vars H.errno H.structs H.lists
abbrev Header.Seen : Type := Joint.Seen H.vectors.args
abbrev Header.seen (s : State) (replies : List Reply := []) : H.Seen := Joint.seen H.vectors.args s replies
/-- How a call ends, by the model. `asks`: not yet; the next listed call is this one. So a model with a list of calls is a rule: given what came back so far, it names the next call or the end.
`gone`: the blocks of the caller that were given back. What the model says of memory in such a block means nothing. New blocks that are still ours stand in `gives.fresh`: ALL of them, so a leak must be named. -/
inductive End where
  | returns (gives : Gives H.answer H.vectors.result H.blocks H.arrays H.vars H.errno H.structs H.lists) (nodes : List (Option Nat) := []) (gone : List (BitVec 64) := [])
  | leaves (i : Fin H.exits.length) (said : H.exits[i].said.Value) (left : H.Left) (fresh : List Fresh := []) (gone : List (BitVec 64) := [])
  | asks (k : Fin H.assumed.length) (words : H.assumed[k].says.Words)
/-- Which end: `none` is the return, `some i` the exit `i`. -/
def End.Is {H : Header} : End H → Option (Fin H.exits.length) → Prop | .returns .., none => True | .leaves i .., some j => i = j | _, _ => False

/-! ## 5. The guard: any place, any value -/
def Hidden : Option Nat → Type | none => Unit | some _ => BitVec 64 × BitVec 64
/-- Slot and guard, counted from address 0, for the guard belongs to another file. -/
def guardData (base : BitVec 64) : (slot : Option Nat) → Hidden slot → List Constant | none, _ => [] | some slot, h => guardedData base slot h.1 h.2 []
def GuardGiven (base : BitVec 64) (s : State) : (slot : Option Nat) → Hidden slot → Prop
  | none, _ => True | some slot, h => h.1.toNat % 8 = 0 ∧ FileData s 0 (guardedData base slot h.1 h.2 [])

/-! ## 6. What the caller supplies -/
def Header.given (base : BitVec 64) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) : Prop :=
  FileData s base (H.tables base) ∧ (∀ p ∈ H.points, p.1.address s = base + BitVec.ofNat 64 p.2) ∧ GuardGiven base s H.guard h ∧ H.vectors.Control s ∧ (∀ w ∈ H.inputs, w.ok s.regs.gpr) ∧
    All E s H.blocks m.blocks ∧ Supplies H.nullable E s H.arrays m.arrays ∧ CodedAll s H.coded m.coded ∧ VariablesGiven base E s H.vars m.vars ∧ ErrnoGiven own [] E s H.errno m.errno ∧ AllStructs E s H.structs m.structs ∧ H.threadReadable s (AllLists E s H.lists m.lists)
def Header.argumentAreas (s : State) (m : H.Held) : List Area := areas s H.blocks m.blocks ++ arrayAreas s H.arrays m.arrays ++ codedAreas s H.coded m.coded
/-- The arrays of structs, and behind them one area for each buffer and each text: how many there are depends on the call, so they are the end of the list. -/
def Header.structAreas (s : State) (m : H.Held) : List Area := Memory.structAreas s H.structs m.structs ++ (Memory.bufferAreas s H.structs m.structs ++ Memory.textAreas s H.structs m.structs)
/-- Positions for `meet`: 0 is the stack, then the structs, then the arrays. The rest stands behind them, and `meet` names none of it. -/
def Header.allAreas (base : BitVec 64) (s : State) (h : Hidden H.guard) (n : Nat) (m : H.Held) : List Area :=
  ⟨true, below s n, n⟩ :: (H.argumentAreas s m ++ (constantAreas 0 (guardData base H.guard h) ++ constantAreas base (H.tables base)) ++ variableAreas base H.vars ++ H.structAreas s m ++ listAreas s H.lists m.lists)
/-- With `errno`, if our own function works with it. It is the only piece of the library's memory that our own steps may touch. -/
def Header.errnoArea (own : Own) : List Area := match H.errno with | false => [] | true => [⟨true, own.errno, 4⟩]
/-- None of these areas lies in the memory of the C library. -/
def AwayFrom (own : Own) (all : List Area) : Prop := ∀ a ∈ all, ∀ q, bytes a.start a.size q → ¬ own.whole q
/-- With blocks that the caller hands over: each area lies wholly in one of them, or away from all of them (with ALL their bytes) and from the library. So an area that is still read after a `free` can't overlap the block, also not through `meet`. The stack lies in none. -/
def AwayOr (own : Own) (n : Nat) (s : State) : (handed : List (BitVec 64 × Nat)) → (all : List Area) → Prop
  | [], all => AwayFrom own all
  | bs, all => AwayFrom own [⟨true, below s n, n⟩] ∧ ∀ a ∈ all, (∀ q, bytes a.start a.size q → ¬ own.whole q) ∨ ∃ b ∈ bs, ∀ q, bytes a.start a.size q → bytes b.1 b.2 q
/-- Premises for a function that calls an allocator. The heap is in order; each block that is handed over is given out, has at least the size that the model says, and stands only once in the list, also not through a second pointer. `reach`: `E.writes`, the bytes that
a run may write at all, holds the library's memory too, for new blocks come out of it; what our own steps may touch is `Header.scopeAll`. -/
structure HeapGiven (own : Own) (E : Env) (handed : List (BitVec 64 × Nat)) : Prop where
  tidy : own.Tidy []
  given : ∀ b ∈ handed, b.1 ≠ 0 ∧ ∃ m, b.2 ≤ m ∧ b.1.toNat + m ≤ 2^55 ∧ own.given [] b.1 m
  once : (handed.map (·.1)).Nodup
  reach : ∀ q, own.whole q → CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q
/-- The plan names only instructions of these codes. The plan is our own list of what each instruction may touch, so whoever uses the claim takes this one. With it one can prove that our own steps never stand in an assumed function (`Inside`). -/
def OnlyThese (plan : AccessPlan) (fs : List Code) : Prop := ∀ p x, plan p = some x → ∃ f ∈ fs, ∃ i < f.text.count, p = Layout.pc f.pc f.text i
/-- Every byte in no written area is as before, but for the library's memory, if one is called. With system calls only for bytes that could be read at the start. `still`: blocks of the caller that were not given back; their other bytes are unchanged, too. -/
def Others (o : Outside) (library : Bool) (own : Own) (s : State) (all : List Area) (V : Bytes) (still : List (BitVec 64 × Nat)) : Prop :=
  match o, library with
  | .system _, l => ∀ q, (memory s q).isSome = true → (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → (l = true → own.whole q → InBlocks still q) → V q = memory s q
  | .quiet, false => OthersUnchanged s all V
  | .quiet, true => ∀ q, (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → ¬ own.whole q → V q = memory s q

/-! ## 7. How a run ends: the only place -/
/-- A certified run with its record, or one step that reads the thread register. -/
def OwnRun (vectors : Bool) (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (n : Nat) (s t : State) : Prop :=
  match vectors with | false => Run E n s t ∧ (Recorded plan E scope n s t ∨ n = 1 ∧ AtThreadRead plan E s) | true => SimdRecord.Log plan E scope n s t
/-- One own step through a register, `br` or `blr`, that lands in our own code. The processor remembers for one instruction how it came (`BTYPE` is not 0), so this step alone runs without the rule of `E` that forbids that.
`row` ties it to a `br` or `blr` whose word stands in the code: without it `step` could be any instruction, also one that writes, and nobody records a landing with its accesses. `there`: the target is one
of the places that the claim names, an instruction that we know stands there and may run; since `BTYPE` is not 0, that says that its page is not guarded. -/
structure Landing (plan : AccessPlan) (E : Env) (lands : List (BitVec 64)) (s v : State) : Prop where
  row : ∃ rn d, (plan s.regs._PC = some (.br ⟨rn⟩, d) ∧ E.code s.regs._PC (IsaWitness.Forms.Impl.Forms.Branch.BR.encode ⟨rn⟩)) ∨ (plan s.regs._PC = some (.blr ⟨rn⟩, d) ∧ E.code s.regs._PC (IsaWitness.Forms.Impl.Forms.Branch.BLR.encode ⟨rn⟩))
  step : Run (Through.anyBranch E) 1 s v
  there : ∃ pc ∈ lands, At E pc v
/-- WHATEVER THE CALLED FUNCTIONS ANSWER, our function comes to an end where `Done` holds. `own`: a certified run of our own code. `far`: a call, or a jump with which a known function ends; at least one return comes, and after EACH return that can come it goes on
so. `last`: a jump; each return of the called function is our end. Of a called function only the two ends are known. `top` is the stack pointer at our entry. Each call stands at one of the places
that the header names for it. `env` (with the bytes that may be written at all) and `scope` (the bytes that our own steps may touch) are functions of the calls so far; `env` is constant today; `scope` follows the blocks that are ours at this moment. If one way of a called function never comes back,
the claim says nothing about that run from there on. `farEnd`, `lastEnd`: the same two for a function that may not come back: nobody shows that a return comes. Our own steps before the call are in no way excused, and after EACH return all is asked as before. -/
inductive Sure (vectors : Bool) (plan : AccessPlan) (env : History → Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (lands : List (BitVec 64)) (top : BitVec 64) (Done : History → State → Prop) : History → State → Prop
  | done {h : History} {s : State} : Done h s → Sure vectors plan env scope fars lands top Done h s
  | own {h : History} {n : Nat} {s t : State} : OwnRun vectors plan (env h) (scope h) n s t → Sure vectors plan env scope fars lands top Done h t → Sure vectors plan env scope fars lands top Done h s
  | land {h : History} {s v : State} : Landing plan (env h) lands s v → Sure vectors plan env scope fars lands top Done h v → Sure vectors plan env scope fars lands top Done h s
  | far {h : History} {k : Nat} {f : Far} {how : How} {s v : State} : fars[k]? = some f → how ≠ .last → s.regs._PC ∈ f.places how → Goes (env h) f.entry how.jump f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0.toNat < top.toNat → (∃ t r, Returns f.outside (env h) v t r f.own h) → (∀ t r, Returns f.outside (env h) v t r f.own h → Sure vectors plan env scope fars lands top Done (⟨k, v, t, r⟩ :: h) t) →
      Sure vectors plan env scope fars lands top Done h s
  | last {h : History} {k : Nat} {f : Far} {s v : State} : fars[k]? = some f → s.regs._PC ∈ f.places .last → Goes (env h) f.entry true f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0 = top → v.regs.gpr[30] = (env h).ret → (∃ t r, Returns f.outside (env h) v t r f.own h) → (∀ t r, Returns f.outside (env h) v t r f.own h → Done (⟨k, v, t, r⟩ :: h) t) →
      Sure vectors plan env scope fars lands top Done h s
  | farEnd {h : History} {k : Nat} {f : Far} {how : How} {s v : State} : fars[k]? = some f → f.mayEnd = true → how ≠ .last → s.regs._PC ∈ f.places how → Goes (env h) f.entry how.jump f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0.toNat < top.toNat → (∀ t r, Returns f.outside (env h) v t r f.own h → Sure vectors plan env scope fars lands top Done (⟨k, v, t, r⟩ :: h) t) →
      Sure vectors plan env scope fars lands top Done h s
  | lastEnd {h : History} {k : Nat} {f : Far} {s v : State} : fars[k]? = some f → f.mayEnd = true → s.regs._PC ∈ f.places .last → Goes (env h) f.entry true f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0 = top → v.regs.gpr[30] = (env h).ret → (∀ t r, Returns f.outside (env h) v t r f.own h → Done (⟨k, v, t, r⟩ :: h) t) →
      Sure vectors plan env scope fars lands top Done h s

/-- `lands`: the places where a register jump may land. Without assumed functions, exits and those: `Ended`, or `VectorEnded` if it works with vector registers, the ends of today. Otherwise `Sure`, and the number of steps can't be named.
`exits`: `Header.inPieces`. -/
def Ends (vectors : Bool) (fars : List Far) (exits : Bool) (lands : List (BitVec 64)) (steps : Option Nat) (plan : AccessPlan) (env : History → Env) (s : State) (scope : History → BitVec 64 → Prop)
    (Done : (full : Bool) → History → State → Prop) : Prop :=
  match fars, exits, lands, vectors, steps with
  | [], false, [], false, steps => Ended steps plan (env []) s (scope []) (Done false [])
  | [], false, [], true, steps => VectorEnded steps plan (env []) s (scope []) (Done false [])
  | fars, _, lands, vectors, none => (vectors = true → Simd.Enabled s) → (env []).ret.toNat < 2^55 → s.regs.gpr[30] = (env []).ret →
      Sure vectors plan env scope fars lands s.regs.SP_EL0 (fun h t => (vectors = true → Simd.Enabled t) ∧ Done true h t) [] s
  | _, _, _, _, some _ => False

def Assumption.far (base : BitVec 64) (own : Own) (s : State) (a : Assumption) : Far :=
  ⟨own, a.outside, a.entry, a.entry.start base s, fun how => (a.places how).map (base + BitVec.ofNat 64 ·), a.says.mayEnd⟩
/-- The assumed functions, and, where one of them deals with blocks, the exits. No call to an exit comes back here: its entry has no places. It stands in the list only so that the way of our function stops there (`Inside`):
what the code behind an exit takes or gives back, the history would not know. -/
def Header.fars (H : Header) (base : BitVec 64) (own : Own) (s : State) : List Far := match H.allocates with
  | false => H.assumed.map (Assumption.far base own s)
  | true => H.assumed.map (Assumption.far base own s) ++ H.exits.map fun e =>
      { own := own, outside := .quiet, entry := .at_ e.distance, target := e.start base, places := fun _ => [], mayEnd := false }
/-- New blocks that are ours after the calls `h`: what the calls handed out, without what they took back. -/
def Header.news : History → List (BitVec 64 × Nat)
  | [] => []
  | c :: h => match H.assumed[c.number]? with
    | some a => c.new a.outside ++ (Header.news h).filter fun b => !(c.gone a.outside).contains b.1
    | none => Header.news h
/-- Every address that was given back. -/
def Header.took : History → List (BitVec 64)
  | [] => []
  | c :: h => (match H.assumed[c.number]? with | some a => c.gone a.outside | none => []) ++ Header.took h
/-- The blocks of the caller that are still there, and those that are gone. Once gone, always gone: if the allocator hands out the same address again, that is a new block. -/
def Header.still (handed : List (BitVec 64 × Nat)) (h : History) : List (BitVec 64 × Nat) := handed.filter fun b => !(H.took h).contains b.1
def Header.gone (handed : List (BitVec 64 × Nat)) (h : History) : List (BitVec 64 × Nat) := handed.filter fun b => (H.took h).contains b.1
/-- All blocks that are ours at this moment, each with the bytes ASKED FOR. The bytes that the library gave beyond them belong to nobody. -/
def Header.mine (handed : List (BitVec 64 × Nat)) (h : History) : List (BitVec 64 × Nat) := H.news h ++ H.still handed h
/-- Some assumed function lends memory. -/
def Header.lends : Bool := H.assumed.any fun a => !a.lends.isEmpty
/-- All that was lent in the calls `h`, address and size. It stays lent to the end of our function: nobody need say "until the next call" of it, see `LentWell`. -/
def Header.lent : History → List (BitVec 64 × Nat)
  | [] => []
  | c :: h => (match H.assumed[c.number]? with | some a => (a.lent c.back).map fun b => (b.1, b.2.1) | none => []) ++ Header.lent h
/-- Where nothing lent may lie after the calls `h`: the written areas, our stack among them, and the blocks that are ours at this moment, each with ALL its bytes, also those that the library gave beyond what was asked for: after `free` a later call may hand them out again. -/
def Header.writes (own : Own) (all : List Area) (handed : List (BitVec 64 × Nat)) (h : History) (q : BitVec 64) : Prop := (∃ a ∈ all, a.written = true ∧ bytes a.start a.size q) ∨ ∃ b ∈ H.mine handed h, own.Block h b.1 q
/-- The bytes that our own steps may touch: the described areas that lie in no block of the caller, and the blocks that are ours at this moment. So nothing can be written into a block that was given back. -/
def Header.scope (all : List Area) (handed : List (BitVec 64 × Nat)) (h : History) : BitVec 64 → Prop := match H.allocates with
  | false => InAreas all
  | true => fun q => (InAreas all q ∧ ¬ InBlocks handed q) ∨ InBlocks (H.mine handed h) q
/-- And what was lent. A write there is not kept away by this, but by the claim: no right to write is assumed, so no step that stores there can be certified. -/
def Header.scopeAll (all : List Area) (handed : List (BitVec 64 × Nat)) (h : History) : BitVec 64 → Prop := match H.lends with
  | false => H.scope all handed h
  | true => fun q => H.scope all handed h q ∨ InBlocks (H.lent h) q
/-- What the model says of blocks at the end is the truth: `fresh` are exactly the new blocks that are still ours, with their sizes, usable and with these contents; `gone` are exactly the caller's blocks that were given back. -/
def Header.Tells (handed : List (BitVec 64 × Nat)) (h : History) (t : State) (V : Bytes) (fresh : List Fresh) (gone : List (BitVec 64)) : Prop := match H.allocates with
  | false => (fresh, gone) = ([], [])
  | true => (fresh.map fun f => (f.at_, f.bytes.length)).Perm (H.news h) ∧ gone.Perm ((H.gone handed h).map (·.1)) ∧
      ∀ f ∈ fresh, Usable t f.at_ f.bytes.length ∧ ∀ (i : Nat) (b : BitVec 8), f.bytes[i]? = some (some b) → V (f.at_ + BitVec.ofNat 64 i) = some b
/-- What we can still use at the end: as `Own.leaves`, and the caller's blocks that are still there. -/
def Own.leavesWith (own : Own) : (still : List (BitVec 64 × Nat)) → BitVec 64 → Prop | [] => own.leaves | bs => fun q => own.leaves q ∨ InBlocks bs q
/-- The described memory at the end. In a block that is gone nothing is said about it: there `W` may hold anything. -/
def Left.HoldsBut {bs : List Block} {as_ : List ArrayArg} {vs : List Variable} {e : Bool} {cs : List CodedArg} {ts : List StructArray} {ls : List ListArg} (base errnoAt : BitVec 64) (s : State) (V : Bytes) (m : Held bs as_ vs e cs ts ls) (l : Left bs as_ vs e ts ls) :
    (gone : List (BitVec 64 × Nat)) → Prop
  | [] => l.Holds base errnoAt s V m
  | bs => ∃ W : Bytes, (∀ q, ¬ InBlocks bs q → W q = V q) ∧ l.Holds base errnoAt s W m

/-! ## 8. The claim -/
/-- This exit lies inside no function that Lean knows, and it is no assumed function. -/
def Header.Away (base : BitVec 64) (e : Exit) : Prop := (∀ c ∈ H.code base :: H.reaches base, Layout.outside c.pc c.text (e.start base) = true) ∧ ∀ a ∈ H.assumed, a.entry ≠ .at_ e.distance
/-- At this distance stands a BRK of our own function, not of one that it calls. -/
def Header.TrapAt (base : BitVec 64) (e : Exit) : Prop := ∃ i imm, i < (H.code base).text.count ∧ Layout.pc (H.code base).pc (H.code base).text i = e.start base ∧ (H.code base).text.op i = .more (.brk ⟨imm⟩)
/-- WHERE EACH EXIT STANDS: outside of all code that Lean knows, or, for the numbers in `traps`, on a BRK of our own function. (The name is from before there were traps.) -/
def ExitsOutside (base : BitVec 64) : Prop := match H.traps with
  | [] => ∀ e ∈ H.exits, (∀ c ∈ H.code base :: H.reaches base, Layout.outside c.pc c.text (e.start base) = true) ∧ ∀ a ∈ H.assumed, a.entry ≠ .at_ e.distance
  | ts => ∀ i (h : i < H.exits.length), if i ∈ ts then H.TrapAt base H.exits[i] else H.Away base H.exits[i]
/-- FOR EACH covered call, and after the same answers, the model allows the trap or another end, never both. And it allows only one content of the memory there, unless the trap stands in `untold`. -/
def Header.TrapsExact (allowed : H.Seen → H.Held → Prop) (value : H.Seen → H.Held → End H → Prop) : Prop := match H.traps with
  | [] => True
  | ts => ∀ x m, allowed { x with replies := [] } m → ∀ i said left fresh gone, i.val ∈ ts → value x m (.leaves i said left fresh gone) →
      (∀ e, value x m e → e.Is (some i)) ∧
      (i.val ∉ H.untold → ∀ said' left' fresh' gone', value x m (.leaves i said' left' fresh' gone') → left' = left)
/-- All premises of one call, with the assumptions. -/
def Header.Premises (models : Models H.assumed) (base : BitVec 64) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat)
    (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) (handed : List (BitVec 64 × Nat)) : Prop :=
  let n := stack (H.seen s) m
  let ours := H.allAreas base s h n m
  let fs := H.code base :: H.reaches base
  (H.signs = true → CanSign s) ∧ EachFrom (fun k a value => a.HoldsLent value H.caller base own E s fs (H.fars base own s) (H.scope (ours ++ H.errnoArea own) handed) (H.writes own (ours ++ H.errnoArea own) handed) k) 0 H.assumed models ∧ (∀ e ∈ H.exits, ∃ w, E.code (e.start base) w) ∧
    H.given base E s own h m ∧ allowed (H.seen s) m ∧ (n ≠ 0 → StackGiven n E s) ∧ ApartAll H.meet (ours ++ H.errnoArea own) ∧ ((H.library || H.errno || H.enters) = true → (H.allocates = false → own.Steady) ∧ own.Starts handed) ∧ ((H.library || H.enters) = true → AwayOr own n s handed ours) ∧
    (H.allocates = true → HeapGiven own E handed ∧ OnlyThese plan fs) ∧ H.fills base own (H.landing base s)

/-- The value of `errno` in a state; `none` if our function doesn't work with it, or if it can't be read there. -/
def errnoIn (e : Bool) (own : Own) (t : State) : Option (BitVec 32) := match e with
  | false => none
  | true => if ((List.range 4).all fun i => (memory t (own.errno + BitVec.ofNat 64 i)).isSome) = true then some (number (memory t) own.errno 4) else none
/-- Does the description give byte `i` of its block a meaning? -/
def Part.covers (p : Part) (i : Nat) : Bool := decide (p.offset ≤ i) && decide (i < p.offset + p.size * p.count)
/-- What stands in one block of a called function when it came back in `t`; `v` is its first state, and the block's address is taken there. Empty for a block that is only read or is scratch space, and for a pointer that is 0. `none`: a byte that belongs to no part, or that can't be read.
In an `update` block that the function left alone these are the old bytes, and after a call that failed whatever stands there. So ask the result first, as a C programmer does. -/
def leftBlock (v t : State) (b : Block) : List (Option (BitVec 8)) :=
  if b.place.address v = 0 then [] else match b.use with
    | .update | .fill => (List.range b.size).map fun i => if b.parts.any (Part.covers · i) then memory t (b.place.address v + BitVec.ofNat 64 i) else none
    | .read | .scratch => []
/-- How many elements an array has, as far as the call tells it; the same numbers as in `ArrayGiven`. `none`: the end is marked in the contents or by a pointer, or nobody names the length. `Assumption.sound` asks for one of the others where the array is filled (`.fill`), but not where it is changed in place (`.update`), such as a text turned into small letters. -/
def leftCount (v : State) (a : ArrayArg) : Option Nat := match a.length with
  | .fixed n => some n
  | .reg r => some (arg 64 v r).toNat
  | .sum k ts => some (ts.foldl (fun n t => n + t.1 * (arg 64 v t.2).toNat) k)
  | .stored p o z => some (if p.address v = 0 then 0 else (number (memory v) (p.address v + BitVec.ofNat 64 o) z).toNat)
  | .computed n p o t => some (n.length v p o t)
  | .asMany p r z => some (((arg 64 v r).toNat - (arg 64 v p).toNat) / z)
  | .anywhere n => some (8 * n)
  | .endAt _ | .upTo .. | .given => none
/-- The same for one array: all its bytes. Empty also for an array that is changed in place and has no `leftCount`: it shows nothing. -/
def leftArray (v t : State) (a : ArrayArg) : List (Option (BitVec 8)) :=
  if a.place.address v = 0 then [] else match a.use, leftCount v a with
    | .update, some n | .fill, some n => (List.range (a.size * n)).map fun i => memory t (a.place.address v + BitVec.ofNat 64 i)
    | _, _ => []
/-- The bytes of each piece of lent memory when the call came back; empty for one that is not there. -/
def Assumption.lentBytes (a : Assumption) (t : State) : List (List (Option (BitVec 8))) := (lentFrom (memory t) (arg 64 t 0) [] a.lends).map fun b => match b.1 with | none => [] | some p => (List.range b.2).map fun i => memory t (p + BitVec.ofNat 64 i)
/-- `Reply.left` of one call: the blocks of the description, then its arrays, so array `j` has the number `d.blocks.length + j`, then what it lends (`Reply.lent`). Empty for a function of the fixed list. NOT in it: `vars`, variables of the program that the called function changes. Two entries that share bytes each show them. Two calls that write to one place: each reply has the bytes of ITS return. -/
def leftBy (all : List Assumption) (c : Call) : List (List (Option (BitVec 8))) := match all[c.number]? with
  | some a => match a.says with
    | .described d | .dealing d _ => d.blocks.map (leftBlock c.first c.back) ++ d.arrays.map (leftArray c.first c.back) ++ a.lentBytes c.back
    | .library _ => []
  | none => []
/-- Element `i` of array `j` of the description `d`, whose elements have `size` bytes. -/
def Reply.element (r : Reply) (d : Described) (j size i : Nat) : Option (BitVec (size * 8)) := r.word (d.blocks.length + j) (size * i) size
/-- The `n`-byte number at byte `at_` of lent memory number `j` of this call. Which function it was, and so where its lent memory begins in `left`, says the header by the number of the reply: nobody can name a wrong description here. `none`: nothing was lent there in this call, or the function lends nothing. -/
def Reply.lent (r : Reply) (H : Header) (j at_ n : Nat) : Option (BitVec (n * 8)) := match H.assumed[r.number]? with
  | some a => (match a.says with | .described d => if a.lends.isEmpty then none else r.word (d.blocks.length + d.arrays.length + j) at_ n | _ => none)
  | none => none
/-- What came back from the listed calls, the first one first. By recursion on the history, so each call adds one step and nothing is computed twice. -/
def repliesOf (all : List Assumption) (e : Bool) (own : Own) (l : List Nat) : History → List Reply
  | [] => []
  | c :: h => if c.number ∈ l then repliesOf all e own l h ++ [⟨c.number, c.back.regs.gpr[0], c.back.regs.gpr[1], lane c.back 0 64, errnoIn e own c.back, c.dealt, leftBy all c⟩] else repliesOf all e own l h
def Header.replies (own : Own) (h : History) : List Reply := match H.listed with | [] => [] | l => repliesOf H.assumed H.errno own l h
/-- This call is the one that the model names: the same function, and at that moment these arguments and contents. -/
def Header.Asked (base : BitVec 64) (own : Own) (E : Env) (h : History) (c : Call) (k : Fin H.assumed.length) (words : H.assumed[k].says.Words) : Prop :=
  c.number = k ∧ H.assumed[k].says.Asks base own h E c.first words
/-- The listed calls are exactly those that the model names, in this order: the latest call is the one that it names after the answers before it, and so on back to the first. -/
def Header.FollowsAll (base : BitVec 64) (own : Own) (E : Env) (value : H.Seen → H.Held → End H → Prop) (s : State) (m : H.Held) : History → Prop
  | [] => True
  | c :: h => FollowsAll base own E value s m h ∧
      (c.number ∈ H.listed → ∃ k words, value (H.seen s (repliesOf H.assumed H.errno own H.listed h)) m (.asks k words) ∧ H.Asked base own E h c k words)
def Header.Follows (base : BitVec 64) (own : Own) (E : Env) (value : H.Seen → H.Held → End H → Prop) (s : State) (m : H.Held) (h : History) : Prop :=
  match H.listed with | [] => True | _ => H.FollowsAll base own E value s m h

/-- Where our function is at its end: back at its caller, or at the exit that the model names, whose first instruction has not run. -/
def Header.Arrives (base : BitVec 64) (E : Env) (s t : State) : End H → Prop
  | .returns .. => t.regs._PC = E.ret ∧ Library.LowFloats s t | .leaves i .. => At E (H.exits[i].start base) t | .asks .. => False
/-- The registers from x`kept` on; without x30 if the function ends with a jump, and `check` prints that. -/
def Header.Keeps (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  match H.endsByJump with | false => KeptAbi H.free18 H.kept s g | true => ∀ j (h : j < 31), H.kept ≤ j → j ≠ 30 → (H.free18 = true → j ≠ 18) → g[j] = s.regs.gpr[j]
/-- What holds there. -/
def Header.Holds (base : BitVec 64) (s : State) (own : Own) (m : H.Held) (n : Nat) (all : List Area) (handed : List (BitVec 64 × Nat)) (h : History) (t : State) : End H → Prop
  | .returns r nodes gone => ∃ g V, H.Tells handed h t V r.fresh gone ∧ atEnd H.outside (own.leavesWith (H.still handed h)) s g s.regs.SP_EL0 none V t ∧ H.Keeps s g ∧ AllPoint s H.lists m.lists g H.nodes nodes ∧ H.answer.Holds s g r.result (lengths H.arrays m.arrays) ∧
      (∀ w ∈ H.results, w.ok g) ∧ H.vectors.Control t ∧ FloatResult.Holds t _ r.float ∧ Others H.outside H.library own s all V (H.still handed h) ∧ r.left.HoldsBut base own.errno s V m (H.gone handed h)
  | .leaves i said left fresh gone => ∃ g d fl V, H.Tells handed h t V fresh gone ∧ atEnd H.outside (own.leavesWith (H.still handed h)) s g (below s d) fl V t ∧ d ≤ n ∧ d % 16 = 0 ∧
      H.exits[i].said.Holds s g said (lengths H.arrays m.arrays) ∧ Others H.outside H.library own s all V (H.still handed h) ∧ left.HoldsBut base own.errno s V m (H.gone handed h)
  | .asks .. => False

/-- THE JOINT CLAIM for the load address `base` (fixed addresses: 0). From every call that meets the premises, and whatever the called functions answer within their descriptions, the function comes to an end
that the model allows (`value` is a relation; `exactly f` for a function that computes one answer): it returns, or it leaves at an exit. There the result, the described memory and the variables hold what the model says, the listed calls were those that the model names, and every
other byte is as before, but for the lent stack and, if a function of the C library is called, the library's own memory. For every place and value of the guard, and for every such memory of the library. `handed`: blocks of the allocator that the caller hands over. -/
def WorksJoint (models : Models H.assumed) (base : BitVec 64) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (steps : Option (H.Seen → H.Held → Nat))
    (value : H.Seen → H.Held → End H → Prop) (handed : H.Seen → H.Held → List (BitVec 64 × Nat) := fun _ _ => []) : Prop :=
  ExitsOutside H base ∧
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called (H.code base) (H.reaches base) plan E s <| ∀ (own : Own) (h : Hidden H.guard) (m : H.Held),
    let hs := H.handed (handed (H.seen s) m)
    H.Premises models base allowed stack plan E s own h m hs →
    let n := stack (H.seen s) m
    let ours := H.allAreas base s h n m
    let all := ours ++ H.errnoArea own
    Ends H.vectors.any (H.fars base own s) H.inPieces (H.lands.map (base + BitVec.ofNat 64 ·)) (steps.map fun k => k (H.seen s) m) plan (fun _ => E) s (H.scopeAll all hs)
      fun full h t => (full = true → H.Follows base own E value s m h) ∧ ∃ e, value (H.seen s (H.replies own h)) m e ∧ (full = true → H.Arrives base E s t e) ∧ H.Holds base s own m n all hs h t e

/-! ## 9. The certificate -/
/-- `fixed`: for programs whose addresses the linker has fixed. `anywhere`: for every load address. -/
inductive Load | fixed | anywhere
def Load.All : Load → (BitVec 64 → Prop) → Prop | .fixed, P => P 0 | .anywhere, P => Claim.Anywhere P

/-- Sizes of what moves with the load address: codes, tables, places of the loader, the slot, variables, the first instruction of each function assumed by name, the first instruction at each exit. -/
def Header.moving (base : BitVec 64) : List Nat := (H.code base :: H.reaches base).map (4 * ·.text.count) ++ (H.tables base).map (·.bytes.length) ++ H.guard.toList.map (fun _ => 8) ++ H.vars.map (·.size) ++
  ((H.assumed.filter fun a => !a.entry.pointer).map fun _ => 4) ++ (H.exits.map fun _ => 4) ++ (H.blocks.filter (·.moves)).map (·.size)
/-- Keep the input-dependent sizes of all blocks except the file slots. -/
def stayingAreas (s : State) : (bs : List Block) → Ins bs → List Area
  | [], _ => []
  | b :: bs, x =>
    if b.moves then stayingAreas s bs x.2 else
      ⟨b.use.writes, b.base s, if (OrNull.option b.null x.1).isSome then b.size else 0⟩ :: stayingAreas s bs x.2
def Header.stayingArguments (s : State) (m : H.Held) : List Area :=
  stayingAreas s H.blocks m.blocks ++ arrayAreas s H.arrays m.arrays ++ codedAreas s H.coded m.coded
/-- Sizes of what stays: stack, structs, arrays, return address, guard, errno, the first instruction of each function behind a pointer, the blocks that the caller hands over. -/
def Header.staying (s : State) (n : Nat) (m : H.Held) (handed : List (BitVec 64 × Nat) := []) : List Nat := n :: (H.stayingArguments s m ++ H.structAreas s m ++ listAreas s H.lists m.lists).map (·.size) ++ [4] ++ H.guard.toList.map (fun _ => 8) ++ (if H.library || H.errno then [4] else []) ++
  ((H.assumed.filter fun a => a.entry.pointer).map fun _ => 4) ++ handed.map (·.2)
/-- As `SmallGuarded`: the example, moved, is an example for all but a few thousand load addresses, for each pair of a thing that moves and one that stays rules out only the places where the two meet.
Load addresses are multiples of 4,096, so a pair of `a` and `b` bytes rules out at most `(a + b) / 4096 + 1` of them. All pairs together: the weighted sum of the sizes is at most `most = 2^23`, that makes 2,048, and one more for each pair. With at most 1,139 pairs
these are 3,187 load addresses, as many as `SmallGuarded` leaves out at most (17 things that move, 67 that stay). With pages of 65,536 bytes these are 1,267 of at least `2^14`. What counts is the number of pairs, not how many of the two kinds there are. That argument is not proved in Lean.
WITH `points` an argument or a field holds an address of the file and moves along. Then the certificate asks for two things more, `pointsFree` and `HoldsMoved`: nothing else in the header hangs on that number, and the conditions hold for the moved call, too. -/
def Header.Small (base : BitVec 64) (s : State) (n : Nat) (m : H.Held) (handed : List (BitVec 64 × Nat) := []) : Prop :=
  (H.moving base).length * (H.staying s n m handed).length ≤ 1139 ∧ (H.moving base).length * (H.staying s n m handed).sum + (H.staying s n m handed).length * (H.moving base).sum ≤ most
def Load.anywhere? : Load → Bool | .fixed => false | .anywhere => true
/-- Where the example may stand. For `.fixed` the claim speaks of load address 0 alone (`Load.All`), so the example must stand there, too: at another address it would show nothing, for a condition can name an address of the file. The only page start below 1 is 0.
For `.anywhere`: at one page start, and `Small` does the rest. -/
def Load.Placed : Load → BitVec 64 → Prop | .fixed, base => base.toNat % 4096 = 0 ∧ base.toNat < 1 | .anywhere, base => CallSafety.Claim.Memory.Placed base
theorem Load.Placed.page : {load : Load} → {base : BitVec 64} → load.Placed base → CallSafety.Claim.Memory.Placed base
  | .fixed, _, ⟨a, b⟩ => ⟨a, Nat.lt_of_lt_of_le b (by decide)⟩ | .anywhere, _, h => h
/-- What the example says of each exit: `stands`, some code is there. For any load address also `away`: not the return address, and in no area of the statement, as for a function assumed by name. -/
def Load.Exits : Load → Prop → Prop → Prop | .fixed, stands, _ => stands | .anywhere, stands, away => stands ∧ away
theorem Load.Exits.stands {load : Load} {a b : Prop} (h : load.Exits a b) : a := by cases load <;> first | exact h | exact h.1
theorem Load.Placed.zero {base : BitVec 64} (h : Load.fixed.Placed base) : base = 0 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h.2)

/-- Two entries of a header may begin at one address only if both are of this kind: a place in the program, described, and only CALLED; and no function that deals with blocks.
At a call x30 is the address behind it, so the place tells which entry is meant. AT A JUMP IT DOESN'T: there two descriptions could contradict each other. -/
def Assumption.onlyCalled (a : Assumption) : Bool :=
  !a.entry.pointer && a.says.described? && a.inner.isEmpty && a.jumps.isEmpty && !a.outside.allocates && !a.outside.isTold
/-- The entries are different, or the same function stands there several times, each time only called. That no place of a call stands twice is checked for the whole header. -/
def entriesSound (l : List Assumption) : Bool := pairwise (fun a b => a.entry != b.entry || (a.onlyCalled && b.onlyCalled)) l
/-- The call that begins in `v` came from a place of this entry. Said only of entries that may stand twice. `Comes` gives it, `Owed` alone doesn't. -/
def Assumption.CalledFrom (base : BitVec 64) (a : Assumption) (v : State) : Prop :=
  a.onlyCalled = true → ∃ d ∈ a.calls, v.regs.gpr[30] = base + BitVec.ofNat 64 d + 4#64
/-- If two assumed functions begin at one address in the call that starts in `s` (NULL is left out), then it is ONE function, named by its place, that stands there twice, only called, each time from other places. Otherwise the assumptions about them could contradict each other.
The claim itself also covers calls in which two pointers are equal. Only the one example must be a call without that. -/
def Header.Distinct (base : BitVec 64) (s : State) : Prop :=
  H.assumed.Pairwise fun a b => a.entry.start base s ≠ 0#64 → a.entry.start base s = b.entry.start base s →
    a.entry = b.entry ∧ a.onlyCalled = true ∧ b.onlyCalled = true ∧ ∀ d ∈ a.everywhere, d ∉ b.everywhere
/-- ONE call in which ALL premises hold together; for `.fixed` at load address 0, for only there the claim speaks (`Load.Placed`). `ends`: an end that the model allows for it; with listed calls: after some answers, and nobody shows that these answers can come. `used`: number of an assumption behind a pointer whose function it really calls. If that function takes a block back, this call gives it one, not NULL. `full`: every struct is there and no array is
empty. The guard shares no byte with the slot, a table or a code. Two tables may overlap, as a linker makes them. For assumed functions by name it says only that some instruction stands at their start, not which one, and not that they behave: that is shown for no library. -/
def Example (load : Load) (full : Bool) (used : Option Nat) (ends : Option (Fin H.exits.length)) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (maxStack : Nat)
    (value : H.Seen → H.Held → End H → Prop) (handed : H.Seen → H.Held → List (BitVec 64 × Nat) := fun _ _ => []) : Prop :=
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held),
    let n := stack (H.seen s) m
    let ours := H.allAreas base s h n m
    let all := ours ++ H.errnoArea own
    let args := H.argumentAreas s m
    let fs := H.code base :: H.reaches base
    let hs := H.handed (handed (H.seen s) m)
    let fars := H.fars base own s
    load.Placed base ∧ Loaded plan E fs ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc (H.code base).pc (H.code base).text 0) s ∧ E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧
    (∃ replies e, (H.listed = [] → replies = []) ∧ value (H.seen s replies) m e ∧ e.Is ends) ∧ (H.signs = true → CanSign s) ∧ (H.vectors.any = true → Simd.Enabled s) ∧ (∀ e ∈ H.exits, load.Exits (∃ w, E.code (e.start base) w) (e.start base ≠ E.ret ∧ ∀ c ∈ all, ∀ i < 4, ¬ bytes c.start c.size (e.start base + BitVec.ofNat 64 i))) ∧
    EachFrom (fun k a value => a.entry.pointer = true → a.Holds value H.caller base own E s fs fars (H.scope all hs) k) 0 H.assumed models ∧
    (∀ k, used = some k → Nth (fun a i => ∃ j, ∃ d ∈ a.places j, ∃ h v, Comes H.outside fars own E s a.entry j (base + BitVec.ofNat 64 d) (a.entry.start base s) h v ∧
      Owed E s a.entry j (a.entry.start base s) a.room v ∧ (a.contract i H.caller base own h).Owes a.room E v ∧ ∀ r, a.outside = .system (.takes r) → arg 64 v r ≠ 0#64) H.assumed models k) ∧
    (∀ a ∈ H.assumed, a.entry.pointer = false → (∃ i, E.code (a.entry.start base s) i) ∧ a.entry.start base s ≠ E.ret ∧ ∀ c ∈ all, ∀ i < 4, ¬ bytes c.start c.size (a.entry.start base s + BitVec.ofNat 64 i)) ∧
    H.given base E s own h m ∧ allowed (H.seen s) m ∧ s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧
    ApartAll H.meet all ∧ (load.anywhere? = true → H.Small base s n m hs) ∧ OutsideCode 0 (guardData base H.guard h) fs ∧
    ApartAll (oneRoot H.blocks H.arrays) (⟨true, below s n, n⟩ :: ((args ++ constantAreas 0 (guardData base H.guard h)).map (fun a => { a with written := true }) ++ constantAreas base (H.tables base) ++
      (variableAreas base H.vars ++ H.errnoArea own).map fun a => { a with written := true }) ++
      (Memory.structAreas s H.structs m.structs).map (fun a => { a with written := true }) ++ (Memory.bufferAreas s H.structs m.structs ++ Memory.textAreas s H.structs m.structs) ++ (listAreas s H.lists m.lists).map fun a => { a with written := true }) ∧
    ((H.library || H.errno || H.enters) = true → (H.allocates = false → own.Steady) ∧ own.Starts hs) ∧ ((H.library || H.enters) = true → AwayOr own n s hs ours ∧ ∀ i < 4, own.bytes [] (own.errno + BitVec.ofNat 64 i)) ∧
    (H.allocates = true → HeapGiven own E hs ∧ OnlyThese plan fs) ∧
    (full = true → (∀ a ∈ args, 0 < a.size) ∧ Ordinary H.blocks H.arrays s m.blocks m.arrays ∧ LongStructs H.structs m.structs ∧ LongLists H.lists m.lists ∧ ∀ a ∈ H.structAreas s m ++ listAreas s H.lists m.lists, 2^32 ≤ a.start.toNat) ∧ H.fills base own (H.landing base s) ∧ H.Distinct base s

/-- What the header says about returning; see WorksOrLeaves. -/
inductive Returning | back | onlyWithout | never  deriving DecidableEq

/-- Where a pointer may stand that nobody else describes: in an argument register of its own, or in a field of 8 bytes of a struct that is read. That struct may be NULL: then the pointer counts as NULL, too. -/
def pointerAt (blocks : List Block) (arrays : List ArrayArg) : Place → Bool
  | .reg r => decide (r < 8) && !((registerRows blocks arrays []).any fun row => row.1 == r)
  | .stored base offset => offset % 8 == 0 && blocks.any fun b => b.place == base && b.use.reads && b.parts.any fun p => p.offset == offset && p.size == 8 && p.count == 1
  | _ => false
/-- Where an argument in `coded` may begin: where a pointer may stand (`pointerAt`), or, if `own`, right behind a struct: one that may not be NULL and has exactly as many bytes as the distance says. `own` is true for the function of the claim and false for a described one. -/
def codedAt (own : Bool) (blocks : List Block) (arrays : List ArrayArg) : Place → Bool
  | .after p n => own && blocks.any fun b => b.place == p && !b.null && b.size == n
  | p => pointerAt blocks arrays p
def codedSound (own : Bool) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (cs : List CodedArg) : Bool :=
  cs.all (fun c => codedAt own blocks arrays c.place && inputs.all fun w => c.place.direct != some w.reg) && ((cs.map (·.place)).eraseDups.length == cs.length)
/-! From JointHanded.lean, unchanged. -/
/-- One field of 8 bytes at byte `o` of a struct. -/
def Part.isPointer (o : Nat) (p : Part) : Bool := p.offset == o && p.size == 8 && p.count == 1
/-- What this field holds. -/
def fieldIn (o : Nat) : (ps : List Part) → Contents ps → Option (BitVec 64)
  | [], _ => none
  | p :: ps, x => if h : Part.isPointer o p = true then some ((x.1[0]'(by simp only [Part.isPointer, Bool.and_eq_true, beq_iff_eq] at h; omega)).setWidth 64) else fieldIn o ps x.2
/-- Is this block at `base`, does our function read it, and does it have such a field? -/
def Block.points (base : Place) (o : Nat) (b : Block) : Bool := b.place == base && (b.use == .read || b.use == .update) && b.parts.any (Part.isPointer o)
/-- The pointer at byte `o` of the struct at `base`; `none` if the struct isn't there. -/
def fieldOf (base : Place) (o : Nat) : (bs : List Block) → Ins bs → Option (BitVec 64)
  | [], _ => none
  | b :: bs, x => if Block.points base o b = true then (OrNull.option b.null x.1).bind (fieldIn o b.parts) else fieldOf base o bs x.2
def pointerIn (blocks : List Block) (args : Args) (m : Ins blocks) : Place → Option (BitVec 64)
  | .reg r => if h : r < 8 then some (args ⟨r, h⟩) else none
  | .stored base o => fieldOf base o blocks m
  | _ => none
/-- At most eight arguments, each of 32 or 64 bits, and such a result. -/
def widths (ws : List Nat) (r : Option Nat) : Bool := decide (ws.length ≤ 8) && ws.all (fun w => w == 32 || w == 64) && r.all (fun w => w == 32 || w == 64)

/-- Results that a description of a called function may have: nothing, the low bits of a register, 128 bits in two registers, or two such results. Not a position in an array, and no result with a tag: they would need proofs of their own. -/
def tellable : Answer → Bool | .void => true | .bits _ low w => low == 0 && decide (w ≤ 64) | .wide _ _ => true | .both a b => tellable a && tellable b | _ => false
def answerRegisters : Answer → List Nat | .bits r _ _ => [r] | .wide lo hi => [lo, hi] | .both a b => answerRegisters a ++ answerRegisters b | _ => []
/-- Registers that hold the result: a description that also `keeps` one of them would contradict itself. -/
def Says.results : Says → List Nat | .library .. => [0] | .described d | .dealing d _ => answerRegisters d.answer

/-- A pointer of 8 bytes, at this distance from the load address, in a variable that the header names and that nobody changes during the call: a whole variable or a field of one. -/
def pointerInVars (vars : List Variable) (d : Nat) : Bool := d % 8 == 0 && vars.any fun v => !v.written && v.parts.any fun p => v.at_ + p.offset == d && p.size == 8 && p.count == 1
/-- What the kernel computes about the header. A function that makes system calls must be allowed to change the library's memory (`library`): Linux itself writes there, for example the time page. Without that the assumption would be false for every
real run. -/
def Assumption.sound (H : Header) (a : Assumption) : Bool :=
  (match a.entry with | .at_ d => decide (0 < d) && decide (d < 2^54) && d % 4 == 0 | .behind p => pointerAt H.blocks H.arrays p | .behindVar d => pointerInVars H.vars d) &&
  !a.everywhere.isEmpty && a.keeps.all (fun r => decide (r < 19) && !a.says.results.contains r) && a.everywhere.all (fun d => decide (d < 2^54) && d % 4 == 0) &&
  ((a.outside == .quiet || a.says.library?) && (!a.says.mayEnd || a.outside != .quiet)) && match a.says with
  | .library f => f.sound && (a.entry.pointer == false || a.outside.allocates) && a.room % 16 == 0 && (match a.outside with | .quiet => f.blocks == .none | .system b => f.blocks == b)
  | .described d => (match a.outside with | .system (.takes r) => d.library && decide (r < 8) | .system (.gives ..) | .system (.moves ..) | .system (.told ..) => false | _ => true) && (!d.errno || (d.library && H.errno)) && Works.headerSound d.blocks d.arrays d.inputs [] 18 d.answer [] a.room && d.blocks.all (fun b => b.use != .scratch) &&
      d.arrays.all (fun b => decide (0 < b.size) && b.use != .scratch && b.length != .given && (b.use.reads || b.length.settled)) && (tellable d.answer && (answerRegisters d.answer).all fun r => decide (r ≤ 17)) && widths d.floats d.float &&
      nullableSound d.arrays d.nullable && codedSound false d.blocks d.arrays d.inputs d.coded && (!d.usesFloat || match H.vectors with | .float .. => true | _ => false) &&
      variablesSound [] d.vars && d.vars.all fun v => H.vars.any fun w => w.at_ == v.at_ && w.size == v.size && (!v.written || w.written)
  -- As for a description, and: the same places in both, each a whole argument register that the description names, or a pointer in a struct that it reads, none twice; an alignment that C knows; the function may change the library's memory.
  | .dealing d may => (match a.outside with | .system (.told more align) => d.library && more == may && [1, 2, 4, 8, 16].contains align | _ => false) &&
      may.all (fun p => match p with
        | .reg r => decide (r < 8) && (d.inputs.any (fun w => w.reg == r && w.low == 0 && w.bits == 64) || (registerRows d.blocks d.arrays []).any fun row => row.1 == r)
        | .stored base o => d.blocks.any (Block.points base o) | _ => false) && (may.eraseDups.length == may.length) && (!d.errno || (d.library && H.errno)) && Works.headerSound d.blocks d.arrays d.inputs [] 18 d.answer [] a.room && d.blocks.all (fun b => b.use != .scratch) &&
      d.arrays.all (fun b => decide (0 < b.size) && b.use != .scratch && b.length != .given && (b.use.reads || b.length.settled)) && (tellable d.answer && (answerRegisters d.answer).all fun r => decide (r ≤ 17)) && widths d.floats d.float &&
      nullableSound d.arrays d.nullable && codedSound false d.blocks d.arrays d.inputs d.coded && (!d.usesFloat || match H.vectors with | .float .. => true | _ => false) &&
      variablesSound [] d.vars && d.vars.all fun v => H.vars.any fun w => w.at_ == v.at_ && w.size == v.size && (!v.written || w.written)
/-- FIRST VERSION. Who lends is described, stands at a place of the program (not behind a pointer), deals with no blocks, and answers with all 64 bits of x0. The header lists its calls: without that the model could say nothing of what was read. Each piece has a size; a pointer is looked for only in a piece before it, and inside that piece; the alignment is one that C knows. -/
def Assumption.lendsSound (a : Assumption) : Bool := a.lends.isEmpty || (!a.entry.pointer && (match a.says with | .described d => (match d.answer with | .bits 0 0 64 => true | _ => false) | _ => false) && !a.outside.allocates && a.jumps.isEmpty &&
  (a.lends.zip (List.range a.lends.length)).all fun (l, i) => decide (0 < l.size) && decide (l.size ≤ 2^32) && [1, 2, 4, 8, 16].contains l.align && match l.at_ with
    | .result plus minus => decide (plus ≤ 2^32) && decide (minus ≤ 2^32)
    | .behind j o => decide (j < i) && match a.lends[j]? with | some b => decide (o + 8 ≤ b.size) | none => false)
/-- Whoever lends stands in `listed`. -/
def Header.lendsListed : Bool := (H.assumed.zip (List.range H.assumed.length)).all fun (a, k) => a.lends.isEmpty || H.listed.contains k
/-- No assumed function named by its place begins inside a table, a variable, a place of the loader or the slot. -/
def Header.startsClear : Bool := H.assumed.all fun (a : Assumption) => match a.entry with
  | .behind _ | .behindVar _ => true
  | .at_ d => H.vars.all (fun v => v.apart d 4) && (H.links.all fun l => decide (l.1 + 8 ≤ d) || decide (d + 4 ≤ l.1)) &&
      (H.guard.toList.all fun g => decide (g + 8 ≤ d) || decide (d + 4 ≤ g)) && H.data.all fun c => decide (d + 4 ≤ c.at_) || decide (c.at_ + c.bytes.length ≤ d)
/-- Pointers that the header names outside of `blocks`, `arrays`, `structs` and `lists`. -/
def Header.pointers : List Place := H.coded.map (·.place) ++ H.points.map (·.1) ++ H.assumed.filterMap fun a => match a.entry with | .behind p => some p | .at_ _ | .behindVar _ => none
/-- As `Memory.byArguments`, for one array of structs. -/
def structsByArguments (blocks : List Block) (t : StructArray) : Bool :=
  t.first.place.byArguments blocks && match t.count with | .is l => l.byArguments blocks | .endsAt p => p.byArguments blocks | .until .. => true
/-- Each landing place is an instruction of a code that the claim compares with the file. Else the premise would speak of a page that has nothing to do with the function. -/
def Header.landsSound : Bool := H.lands.all fun d => (H.code 0 :: H.reaches 0).any fun c => let first := (Layout.pc c.pc c.text 0).toNat; decide (first ≤ d) && (d - first) % 4 == 0 && decide (d < first + 4 * c.text.count)
/-- The places in `slots`: whole words of the loader's table, apart from each other, from all tables, variables, `links`, the slot of the guard and the starts of assumed functions. Some assumed function may change the library's memory: otherwise the premise in `Header.fills` would
keep nothing of ours away from them. That it is the function BEHIND the slot, Lean doesn't know; `check` compares it with the file. -/
def Header.slotsSound : Bool := H.slots.isEmpty || (H.library && pairwise (fun a b => decide (a + 8 ≤ b) || decide (b + 8 ≤ a)) H.slots && H.slots.all fun d => decide (0 < d) && d % 8 == 0 && decide (d + 8 ≤ 2^54) && H.vars.all (fun v => v.apart d 8) &&
  (H.links.all fun l => decide (l.1 + 8 ≤ d) || decide (d + 8 ≤ l.1)) && (H.guard.toList.all fun g => decide (g + 8 ≤ d) || decide (d + 8 ≤ g)) && (H.data.all fun c => decide (d + 8 ≤ c.at_) || decide (c.at_ + c.bytes.length ≤ d)) &&
  H.assumed.all fun a => match a.entry with | .at_ e => decide (e + 4 ≤ d) || decide (d + 8 ≤ e) | .behind _ | .behindVar _ => true)
/-- To which allocator a function belongs that deals with blocks: `some true`, the C library's; `some false`, the program's own; `none`, the one of the others, because its author says so (`oneHeap`). -/
def Assumption.family (a : Assumption) : Option Bool :=
  match a.says with
  | .library .malloc | .library .calloc | .library .realloc | .library .reallocarray | .library .free => some true
  | .library _ => some false
  | .described d | .dealing d _ => if d.oneHeap then none else some false

/-- The claim knows only ONE heap: a block that one of the assumed functions handed out may go back to any other that takes blocks. So malloc and an allocator of the program's own don't stand together. ASSUMED, and not checked: that several allocators of the program's own belong together. Two of them that don't pass here, too; whoever reads the result must be told. -/
def Header.oneFamily (H : Header) : Bool :=
  let handlers := H.assumed.filter (·.outside.allocates)
  handlers.all (·.family != some false) || handlers.all (·.family != some true)

/-- Exits beside an allocator only if every assumed function that can hand out a block stands in `listed`. Then the statement sees each of its answers, and can say that the function leaves exactly if there was no block. Without it a model
could say no more than "a block, or it leaves", and a function that always leaves would meet that. The new blocks that are still ours at the exit stand in `fresh`; without the list nobody could say from which call they are. -/
def Header.exitsTold : Bool := H.exits.isEmpty || (List.range H.assumed.length).all fun k => match H.assumed[k]? with
  | some a => !a.outside.handsOutAny || H.listed.contains k
  | none => true
def Described.noStart (d : Described) : Bool :=
  noStarts d.blocks d.arrays && d.coded.all (fun c => !c.place.hasStart)

def Blocks.noStart : Blocks → Bool
  | .told ps _ => ps.all (fun p => !p.hasStart)
  | .none | .gives .. | .takes .. | .moves .. => true

/-- The places that a description names. The address in `entry` may begin with `.start`: `pointerAt` wants it in a struct of the header, and `startsSound` says which of those may. -/
def Assumption.noStart (a : Assumption) : Bool :=
  (match a.outside with | .system b => b.noStart | .quiet => true) &&
  (match a.says with
   | .library f => f.blocks.noStart
   | .described d => d.noStart
   | .dealing d ps => d.noStart && ps.all (fun p => !p.hasStart))

def structNoStart (t : StructArray) : Bool :=
  !t.first.place.hasStart && match t.count with
    | .is l => !l.hasStart
    | .endsAt p => !p.hasStart
    | .until .. => true

def listNoStart (l : ListArg) : Bool := !l.chain.start.hasStart && !l.node.place.hasStart

def Header.otherNoStart : Bool :=
  H.assumed.all Assumption.noStart && H.structs.all structNoStart && H.lists.all listNoStart &&
  H.points.all (fun p => !p.1.hasStart) && H.coded.all (fun c => !c.place.hasStart) &&
  H.arrays.all (fun a => !a.length.hasStart)

/-- Indices as in allAreas. Out-of-range indices are already rejected by meetSound. -/
def Header.meetPlaces : List Place :=
  .belowSP 0 :: (H.blocks.map (·.place) ++ H.arrays.map (·.place))
def Header.meetNoStart : Bool :=
  H.meet.all fun m => H.meetPlaces[m.1]?.all (fun p => !p.hasStart) &&
    H.meetPlaces[m.2.1]?.all (fun p => !p.hasStart)

def Described.noThread (d : Described) : Bool :=
  noThreads d.blocks d.arrays && d.coded.all (fun c => !c.place.hasThread)
def Assumption.noThread (a : Assumption) : Bool :=
  (match a.entry with | .behind p => !p.hasThread | .at_ .. | .behindVar .. => true) &&
  (match a.outside with | .system (.told ps _) => ps.all (fun p => !p.hasThread) | _ => true) &&
  (match a.says with
   | .library f => (match f.blocks with | .told ps _ => ps.all (fun p => !p.hasThread) | _ => true)
   | .described d => d.noThread
   | .dealing d ps => d.noThread && ps.all (fun p => !p.hasThread))
/-- WHERE A PLACE OF THE THREAD MAY STAND, all in one definition: only directly as the place of a block of this header, of one part that fills it, never NULL, never loose. In no other field, at any depth. And not in a function that works with vector registers: there the read of the thread register has no step.
Whoever adds a field with a `Place` in it, or widens another check: add it here. -/
def Header.threadsSound : Bool :=
  (!H.threads || !H.vectors.any) && H.blocks.all (fun b => match b.place with
    | .thread _ => !b.null && !b.loose && (match b.parts with | [p] => p.offset == 0 && p.size * p.count == b.size | _ => false)
    | p => !p.hasThread) &&
  H.arrays.all (fun a => !a.place.hasThread && !a.length.hasThread) && H.coded.all (fun c => !c.place.hasThread) && H.points.all (fun p => !p.1.hasThread) &&
  H.structs.all (fun t => !t.first.place.hasThread && match t.count with | .is l => !l.hasThread | .endsAt p => !p.hasThread | .until .. => true) &&
  H.lists.all (fun l => !l.chain.start.hasThread && !l.node.place.hasThread) && H.assumed.all Assumption.noThread
/-- Each trap is one of the exits, none twice, and says nothing of registers. Not beside a function that deals with blocks: there `Header.fars` enters each exit as a function that is assumed, and a place of our own code is none. -/
def Header.trapsSound : Bool :=
  (H.traps.isEmpty || !H.allocates) && H.traps.eraseDups.length == H.traps.length && H.untold.all H.traps.contains &&
  H.traps.all fun i => match H.exits[i]? with | some e => (match e.said with | .void => true | _ => false) | none => false
/-- The joint header alone permits chosen array lengths and file slots. -/
def Header.sound (maxStack : Nat) : Bool :=
  (H.threadsSound && H.trapsSound) && startsSound H.blocks H.arrays && H.otherNoStart && H.meetNoStart &&
  (Works.headerSound H.blocks H.arrays H.inputs H.meet H.kept H.answer H.results maxStack true true && constantsSound H.data && variablesSound (H.links.map (fun l => ⟨l.1, bytes8 0⟩) ++ H.data) H.vars &&
  pairwise (fun a b => decide (a.1 + 8 ≤ b.1) || decide (b.1 + 8 ≤ a.1)) H.links && H.links.all (fun l => decide (0 < l.1) && l.1 % 8 == 0 && decide (l.1 + 8 ≤ 2^54) && decide (l.2 < 2^54) &&
    H.data.all fun c => decide (c.at_ + c.bytes.length ≤ l.1) || decide (l.1 + 8 ≤ c.at_)) &&
  (match H.guard with | none => true | some slot => guardedSound slot H.data && H.vars.all (fun v => v.apart slot 8) && H.links.all fun l => decide (l.1 + 8 ≤ slot) || decide (slot + 8 ≤ l.1)) &&
  nullableSound H.arrays H.nullable && codedSound true H.blocks H.arrays H.inputs H.coded && H.points.all (fun p => pointerAt H.blocks H.arrays p.1 && decide (0 < p.2) && decide (p.2 < 2^54)) && ((H.points.map (·.1)).eraseDups.length == H.points.length) &&
  H.assumed.all (Assumption.sound H) && H.oneFamily && (H.heapSaid && H.lendsListed && H.assumed.all Assumption.lendsSound) &&
  H.startsClear && entriesSound H.assumed &&
  ((H.assumed.flatMap fun a => a.everywhere).eraseDups.length == (H.assumed.flatMap fun a => a.everywhere).length) &&
  H.exitsTold && H.exits.all (fun e => decide (0 < e.distance) && decide (e.distance < 2^54) && e.distance % 4 == 0 && tellable e.said && e.said.sound []) && ((H.exits.map (·.distance)).eraseDups.length == H.exits.length) &&
  structsSound H.blocks H.arrays H.inputs (H.pointers ++ H.lists.map (·.chain.start)) H.structs && listsSound H.blocks H.arrays H.inputs H.pointers H.lists &&
  (H.nodes.isEmpty || (tellable H.answer && H.nodes.all (fun n => decide (n.1 < 8) && decide (n.2 < H.lists.length) && !(answerRegisters H.answer).contains n.1) && pairwise (fun a b => a.1 != b.1) H.nodes)) && widths H.vectors.args H.vectors.result && (H.landsSound && H.slotsSound) && H.listed.all fun k => decide (k < H.assumed.length))

def argOf (a : Args) (r : Nat) : BitVec 64 := if h : r < 8 then a ⟨r, h⟩ else 0
/-- The arguments that a description READS are the same: addresses with 64 bits, a count of `w` bits and the numbers in `inputs` only with the bits that count. -/
def Described.SameArguments (d : Described) (a b : Args) : Prop :=
  (∀ w ∈ d.inputs, (argOf a w.reg).extractLsb' w.low w.bits = (argOf b w.reg).extractLsb' w.low w.bits) ∧
  (∀ x ∈ d.arrays, match x.length with | .computed (.reg r w _) _ _ _ => (argOf a r).extractLsb' 0 w = (argOf b r).extractLsb' 0 w | _ => True) ∧
  (∀ x ∈ d.coded, ∀ r, x.place.direct = some r → argOf a r = argOf b r) ∧
    ∀ r ∈ (registerRows d.blocks (d.arrays.map fun x => { x with length := match x.length with | .computed (.reg ..) .. => .fixed 0 | l => l }) []).map (·.1), argOf a r = argOf b r
/-- What the author proves about the model of an assumed function: for every allowed call there is an answer, and in each one NULL stays NULL, permitted values stay permitted, and a list keeps its length; the model looks only at arguments
that the description reads and at contents that the function reads. -/
def Says.Fair : (w : Says) → w.Model → Prop
  | .library .., _ => True
  | .described d, value => (∀ c ∈ d.coded, c.Settled) ∧ (∀ c m, d.allowed c m → (∃ out, value c m out) ∧ ∀ out, value c m out →
      KeepsNull d.blocks m.blocks out.left.blocks ∧ KeepsValid d.blocks m.blocks out.left.blocks ∧ KeepsLength d.arrays m.arrays out.left.arrays) ∧
      ∀ c c' m m', d.SameArguments c.x c'.x → c.v = c'.v → SameBlocks d.blocks m.blocks m'.blocks → SameArrays d.arrays m.arrays m'.arrays → m.vars = m'.vars → m.errno = m'.errno → m.coded = m'.coded →
        value c m = value c' m' ∧ d.allowed c m = d.allowed c' m'
  /- As for a description. AND THERE IS AN ANSWER WITHOUT A NEW BLOCK for every allowed call, for the library may have no memory left: otherwise the assumption would be false then, and everything would follow from it. In every answer: only blocks are gone that stand at one of the places, none twice,
  and each new block has at least one byte. A function that may not come back needs only AN answer: without memory it is allowed not to come back, so nothing false is assumed. -/
  | .dealing d may, value => (∀ c ∈ d.coded, c.Settled) ∧ (∀ c m, d.allowed c m → (∃ out gone, value c m out gone ∧ (match d.mayEnd with | false => out.fresh = [] | true => True)) ∧ ∀ out gone, value c m out gone →
      KeepsNull d.blocks m.blocks out.left.blocks ∧ KeepsValid d.blocks m.blocks out.left.blocks ∧ KeepsLength d.arrays m.arrays out.left.arrays ∧
      gone.Nodup ∧ (∀ p ∈ gone, p ≠ 0#64 ∧ ∃ x ∈ may, pointerIn d.blocks c.x m.blocks x = some p) ∧ ∀ f ∈ out.fresh, f.bytes ≠ []) ∧
      ∀ c c' m m', d.SameArguments c.x c'.x → c.v = c'.v → SameBlocks d.blocks m.blocks m'.blocks → SameArrays d.arrays m.arrays m'.arrays → m.vars = m'.vars → m.errno = m'.errno → m.coded = m'.coded →
        value c m = value c' m' ∧ d.allowed c m = d.allowed c' m'
/-- What a description asks can be met: some call supplies it. -/
def Says.Possible (room : Nat) (library : Bool) : (w : Says) → w.Model → Prop | .library .., _ => True | .described d, m => ∃ base own h E v, Placed base ∧ (d.contract m library base own h).Owes room E v | .dealing d may, m => ∃ base own h E v, Placed base ∧ (d.dealing m may library base own h).Owes room E v
/-- PROVED, once for all: `never_contradicts_quiet` in JointClaimNever. A described function that passes the header check and is `Fair` does not contradict itself. Whatever supplies what it asks, some state meets everything that it
promises. That contains: the same call fixes the lengths and contents of every form that a description may use. -/
def NeverContradicts : Prop := ∀ (H : Header) (a : Assumption) (value : a.says.Model) (base : BitVec 64) (own : Own) (E : Env) (s v : State) (how : How) (h : History), a ∈ H.assumed → own.Steady → a.outside = .quiet → Assumption.sound H a = true → a.says.described? = true →
  a.says.Fair value → Placed base → E.Safe → Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract value H.caller base own h).Owes a.room E v →
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Kept a.outside H.signs how (a.contract value H.caller base own h) E a.room v t own h
/-- `Bounded`: if a function is assumed as told (`.told`), each block that the caller holds at the start ends at or below 2^55. Each start that meets the claim's conditions has this (`bounded_of_heap` in JointHeap). For a header without such a function it says nothing. -/
def Bounded (H : Header) (start : Own) : Prop := ∀ a ∈ H.assumed, a.outside.isTold = true → ∀ p m, start.given [] p m → start.whole p → p.toNat + m ≤ 2^55

/-- PROVED, once for all: `own_exists` in JointClaimOwnAll, with a memory in which `malloc`, `calloc` and `realloc` always answer NULL. The same for functions that make system calls or deal with blocks, all of them TOGETHER. `comes`, `bytes` and `given` are ours to choose there, so the question is whether they can be chosen at all. For every start with the heap
in order there is a memory of the library that begins like it, that goes on over every call as `GoesOn` says, and with which every assumption about such a function holds. The functions without system calls stand in `NeverContradicts`; here only that the library's memory goes on over their calls.
Why this belongs to `Example`, which brings an `own` of its own: the premises look at `own` only at its start, in `Steady` and in the assumptions. So from that `own` this makes one that fits, with the same start. `Example` gives `Distinct`, too.
WHAT IT DOES NOT SHOW: that `malloc` can give a block. Here it may always answer NULL. That needs one proved call that ends in `Own.New`, once, not for each header. -/
def OwnExists : Prop := ∀ (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State), (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → Placed base → E.Safe →
  (∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))) →
  Bounded H start → H.Distinct base s → (H.allocates = true → start.Tidy []) → (∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) →
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧ (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ (H.allocates = false → own.Steady) ∧
      (∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) ∧
      ∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models

/-- Each place of a call or a jump lies in a code that Lean knows, and behind a call there is an instruction. -/
def PlacesInside (base : BitVec 64) : Prop := ∀ a ∈ H.assumed, ∀ d ∈ a.everywhere,
  ∃ f ∈ H.code base :: H.reaches base, ∃ i, (if d ∈ a.calls then i + 1 else i) < f.text.count ∧ base + BitVec.ofNat 64 d = Layout.pc f.pc f.text i
/-- No assumed function named by its place begins in a code that Lean knows. -/
def AssumedOutside (base : BitVec 64) : Prop := ∀ a ∈ H.assumed, ∀ d, a.entry = .at_ d → Through.Apart (base + BitVec.ofNat 64 d) (H.code base :: H.reaches base)
/-- Tables, variables and the slot share no byte with the code. -/
def MemoryOutside (base : BitVec 64) : Prop :=
  OutsideCode base (H.tables base ++ (H.guard.toList.map fun slot => ⟨slot, bytes8 0⟩)) (H.code base :: H.reaches base) ∧ VariablesOutside base H.vars (H.code base :: H.reaches base)

/-- The loads at a register plus a fixed offset that leave the register as it is. The machine allows them at any byte of ordinary memory (LoadAnyAddress.lean, OpStepSigned.lean). -/
def plainLoad : Listing.Op → Bool
  | .ldrU _ | .ldrhU _ | .ldrshU _ | .ldrswU _ | .ldur _ | .ldurh _ | .ldursh _ | .ldursw _ => true
  | _ => false
/-- As `Code.aligned`, but a plain load may also state 1. Then the claim says nothing about the alignment of that load. -/
def alignedLoads (f : Code) : Bool :=
  (List.range f.text.count).all fun i => f.width i == align (f.text.op i) || (f.width i == 1 && plainLoad (f.text.op i))
/-- An argument in `coded` begins at any byte, and so does each part of it. So with one, the plain loads need not state their alignment, whatever they read. The message must name
each load that states 1 where `align` says more, also in the functions that are called: Lean does not see it if the message forgets one. Stores and all other loads state their
alignment as before, and without such an argument every instruction does, but for the 8-byte `ldr` beside an array `.anywhere`: see `alignedFor`. -/
def alignedIn (coded : List CodedArg) (arrays : List ArrayArg) (f : Code) (reaches : List Code) : Bool :=
  match coded with
  | [] => alignedFor arrays f && reaches.all Code.aligned
  | _ :: _ => (f :: reaches).all alignedLoads

/-- What may stand in `Header.unalignedLoads`: the plain loads, `ldr` and `ldrh` that move the register behind the load, and `ldr` with an index register. -/
def unalignedLoad : Listing.Op → Bool
  | .ldrPost _ | .ldrhPost _ | .ldrReg _ => true
  | op => plainLoad op
/-- What may stand in `Header.unalignedStores`: `str`, `stur`, `strh` and `sturh`, so 2, 4 or 8 bytes, at a register plus a fixed offset. -/
def unalignedStore : Listing.Op → Bool
  | .strU _ | .stur _ | .strhU _ | .sturh _ => true
  | _ => false
/-- Entry `(k, i)`: instruction `i` of function `k`, of a kind that `ok` takes, for which the listing states 1 where more is full. -/
def statesOne (ok : Listing.Op → Bool) (fs : List Code) (p : Nat × Nat) : Bool := match fs[p.1]? with
  | some f => decide (p.2 < f.text.count) && f.width p.2 == 1 && ok (f.text.op p.2) && decide (1 < align (f.text.op p.2))
  | none => false
/-- Each entry comes behind the one before it, so none stands there twice. -/
def rising : List (Nat × Nat) → Bool
  | a :: b :: more => (decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))) && rising (b :: more)
  | _ => true
/-- The alignments that the listings state, with the two lists of the header. Both empty: `alignedIn`, as before. Otherwise every instruction states its full alignment or stands in one of the lists, each entry is of the kind of
its list, and no array begins at any address (`.anywhere`). -/
def alignedBoth (unalignedLoads unalignedStores : List (Nat × Nat)) (coded : List CodedArg) (arrays : List ArrayArg) (f : Code) (reaches : List Code) : Bool :=
  if unalignedLoads.isEmpty && unalignedStores.isEmpty then alignedIn coded arrays f reaches else
    rising unalignedLoads && rising unalignedStores && !arrays.any ArrayArg.anyAddress &&
    unalignedLoads.all (statesOne unalignedLoad (f :: reaches)) && unalignedStores.all (statesOne unalignedStore (f :: reaches)) &&
      (List.range (f :: reaches).length).all fun k => match (f :: reaches)[k]? with
        | some g => (List.range g.text.count).all fun i => g.width i == align (g.text.op i) || unalignedLoads.contains (k, i) || unalignedStores.contains (k, i)
        | none => true

/-! ## Pointers into a file that is loaded anywhere
With `points` an argument or a field holds an address of the file. If the file moves, this number moves along, and nothing else does. So that one example stands for nearly every load address, no premise may name a number for it: `pointsFree` is computed from the header, `HoldsMoved` is proved about the example. -/
/-- The pointers in memory on the way to this place: where each one stands, counted from its root. -/
def pointersTo : Place → List (Root × Int)
  | .stored b o => (b.split.1, b.split.2 + o) :: pointersTo b
  | .before b _ | .after b _ => pointersTo b
  | .plus b c _ _ => pointersTo b ++ pointersTo c
  | .reg _ | .belowSP _ | .start _ | .thread _ => []
/-- Do these `size` bytes share one with the pointer that stands at `p`? A pointer in a register stands in no bytes. -/
def sharesPointer (p : Place) (r : Root) (at_ : Int) (size : Nat) : Bool := match p with
  | .stored b o => r == b.split.1 && decide (at_ < b.split.2 + o + 8) && decide (b.split.2 + o < at_ + size)
  | _ => false
/-- Is `q` counted from the pointer at `p`, straight or through further pointers? Then it moves along. A place `.plus` moves along with its address, with the address of its number, and if the number is read from bytes of the pointer. -/
def countedFrom (p : Place) : Place → Bool
  | .plus b c o z => countedFrom p b || countedFrom p c || sharesPointer p c.split.1 (c.split.2 + o) z
  | q => q.split.1 == p.split.1 || (pointersTo q).any fun w => w.1 == p.split.1 || sharesPointer p w.1 w.2 8
/-- Is this length a number that is read from bytes of the pointer at `p`, or from memory behind it? -/
def lengthFrom (p : Place) : Length → Bool
  | .stored q o z | .computed (.stored q o z _) _ _ _ => countedFrom p q || sharesPointer p q.split.1 (q.split.2 + o) z
  | _ => false
/-- Does `q` stand in the same struct as the pointer at `p`: counted from the same root? -/
def besidePointer (p q : Place) : Bool := match p with | .stored b _ => q.split.1 == b.split.1 | _ => false
/-- May this array hold bytes of the pointer at `p`? With a length that the call gives: unless it begins behind them. With a beginning that a number in memory gives: if it is counted from the same root. -/
def arrayShares (p : Place) (a : ArrayArg) : Bool := match a.place, a.length with
  | .plus b _ _ _, _ => besidePointer p b
  | _, .fixed n => sharesPointer p a.place.split.1 a.place.split.2 (a.size * n)
  | _, _ => match p with | .stored b o => a.place.split.1 == b.split.1 && decide (a.place.split.2 < b.split.2 + o + 8) | _ => false
/-- The number of the pointer at `p` stands nowhere else in the header: no range for it, no second block or array over its bytes, no length and no end read from it, and nothing described behind it. What stands behind it lies in the file: name it by its distance. -/
def Header.pointFree (p : Place) : Bool :=
  H.inputs.all (fun w => p.direct != some w.reg) &&
  (match p with
    | .stored b o => (H.blocks.filter fun c => sharesPointer p c.place.split.1 c.place.split.2 c.size).length == 1 && H.blocks.all fun c => c.place != b || c.parts.all fun q => q.offset != o || q.valid.isEmpty
    | _ => true) &&
  H.blocks.all (fun c => !countedFrom p c.place) && H.arrays.all (fun a => !countedFrom p a.place && !lengthFrom p a.length && !arrayShares p a) &&
  H.coded.all (fun c => !countedFrom p c.place && !besidePointer p c.place) && H.lists.all (fun l => !countedFrom p l.chain.start && !besidePointer p l.chain.start) &&
  H.structs.all (fun t => !countedFrom p t.first.place && !besidePointer p t.first.place && match t.count with | .is l => !lengthFrom p l | .endsAt q => !countedFrom p q | .until .. => true) &&
  H.assumed.all fun a => match a.entry with | .behind q => !countedFrom p q | .at_ _ | .behindVar _ => true
def Header.pointsFree : Bool := H.points.all fun p => H.pointFree p.1
/-- Equal but for the fields at these offsets. -/
def sameParts (moves : Nat → Bool) : (ps : List Part) → Contents ps → Contents ps → Prop
  | [], _, _ => True
  | p :: ps, x, y => (moves p.offset = false → y.1 = x.1) ∧ sameParts moves ps x.2 y.2
/-- Equal but for the fields at these places. A block that isn't there stays away. -/
def sameBlocksBut (moves : List Place) : (bs : List Block) → Ins bs → Ins bs → Prop
  | [], _, _ => True
  | b :: bs, x, y => (match OrNull.option b.null x.1, OrNull.option b.null y.1 with
      | some u, some v => sameParts (fun o => moves.contains (.stored b.place o)) b.parts u v
      | none, none => True
      | _, _ => False) ∧ sameBlocksBut moves bs x.2 y.2
/-- What the model gets if the file is loaded at `base` and nothing else changes: at the places of `points` stands `base` plus the distance, and everything else is as before. -/
structure Header.MovedTo (base : BitVec 64) (x x' : H.Seen) (m m' : H.Held) : Prop where
  there : ∀ p ∈ H.points, pointerIn H.blocks x'.x m'.blocks p.1 = some (base + BitVec.ofNat 64 p.2)
  registers : ∀ r : Fin 8, (∀ p ∈ H.points, p.1 ≠ .reg r.val) → x'.x r = x.x r
  floats : x'.v = x.v
  replies : x'.replies = x.replies
  blocks : sameBlocksBut (H.points.map (·.1)) H.blocks m.blocks m'.blocks
  arrays : m'.arrays = m.arrays
  vars : m'.vars = m.vars
  errno : m'.errno = m.errno
  coded : m'.coded = m.coded
  structs : m'.structs = m.structs
  lists : m'.lists = m.lists
/-- The condition for the example. Without `points`, or at fixed addresses: `allowed`. Else besides: at EVERY load address the moved call is allowed, too, lends as much stack, hands over the same blocks, and the model lets it end in the same way.
NOT SAID: that the moved call also comes to the function that `used` names. Code can compare an address of the file with a fixed number, with `points` or without; so a call of that function is shown at the example's own load address. -/
def Header.HoldsMoved (load : Load) (ends : Option (Fin H.exits.length)) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (value : H.Seen → H.Held → End H → Prop) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (x : H.Seen) (m : H.Held) : Prop :=
  match H.points, load with
  | [], _ | _ :: _, .fixed => allowed x m
  | _ :: _, .anywhere => allowed x m ∧ ∀ base x' m', CallSafety.Claim.Memory.Placed base → H.MovedTo base x x' m m' → allowed x' m' ∧ stack x' m' = stack x m ∧ handed x' m' = handed x m ∧
      ∃ replies e, (H.listed = [] → replies = []) ∧ value { x' with replies := replies } m' e ∧ e.Is ends
/-- How an author proves it, for every header. -/
theorem Header.HoldsMoved.intro {H : Header} {load : Load} {ends : Option (Fin H.exits.length)} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {value : H.Seen → H.Held → End H → Prop} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)}
    {x : H.Seen} {m : H.Held} (here : allowed x m) (there : ∀ base x' m', CallSafety.Claim.Memory.Placed base → H.MovedTo base x x' m m' → allowed x' m' ∧ stack x' m' = stack x m ∧ handed x' m' = handed x m ∧
      ∃ replies e, (H.listed = [] → replies = []) ∧ value { x' with replies := replies } m' e ∧ e.Is ends) : H.HoldsMoved load ends allowed stack value handed x m := by
  unfold Header.HoldsMoved
  split
  · exact here
  · exact here
  · exact ⟨here, there⟩

/-- Everything that must be proved about one function. `Choice`: the claim holds for each choice of the models of the assumed functions, "whatever the comparison computes"; for one fixed model take `Unit`. -/
structure CertifiedJoint {Choice : Type} (load : Load) (returning : Returning) (models : Choice → Models H.assumed) (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (maxStack : Nat) (steps : Option (H.Seen → H.Held → Nat)) (value : Choice → H.Seen → H.Held → End H → Prop) (handed : H.Seen → H.Held → List (BitVec 64 × Nat) := fun _ _ => []) : Prop where
  sound : H.sound maxStack = true
  /-- The number of the bytes in `coded` is fixed by the bytes. -/
  settled : ∀ c ∈ H.coded, c.Settled
  fair : ∀ c, Each (fun a m => a.says.Fair m ∧ a.says.Possible a.room H.library m) H.assumed (models c)
  outside : load.All fun base => MemoryOutside H base ∧ AssumedOutside H base ∧ PlacesInside H base
  /-- The alignments that the listings state are the full ones. Three exceptions: a load or store that the header names (`unalignedLoads`, `unalignedStores`), see `alignedBoth`; with an argument in `coded` and both lists empty the
  plain loads, in the function and in all that it calls, see `alignedIn`; and with an array `.anywhere`, nothing in `coded` and both lists empty the 8-byte `ldr` at a fixed offset in the function itself, see `alignedFor`. -/
  aligned : load.All fun base => alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays (H.code base) (H.reaches base) = true
  /-- The conditions name only x0 to x7, and nothing but `points` hangs on a pointer into the file: needed where the example is moved. -/
  byArguments : (!load.anywhere? || (Memory.byArguments H.blocks H.arrays H.inputs && H.structs.all (structsByArguments H.blocks) && (H.lists.all fun l => l.chain.start.byArguments H.blocks) && H.pointsFree)) = true
  dataAligned : ((H.data.isEmpty && H.links.isEmpty && H.vars.isEmpty && H.structs.isEmpty && H.lists.isEmpty && H.guard.isNone) || !H.arrays.any ArrayArg.anyAddress) = true
  bounded : ∀ (base : BitVec 64) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held), H.given base E s own h m → allowed (H.seen s) m → stack (H.seen s) m ≤ maxStack ∧ stack (H.seen s) m % 16 = 0
  told : H.answer.untold = anyOf
  shiftsTold : shifted (H.structs.map (·.first) ++ H.lists.map (·.node) ++ H.blocks) H.arrays = shifts
  /-- `back`: some call with everything there returns. `never`: no allowed call returns. `onlyWithout`: some call returns, but none with everything there. The one that is denied has the plain `allowed`: that says more. -/
  returns : match returning with
    | .back => ∃ c, Example H load true none none (models c) (H.HoldsMoved load none allowed stack (value c) handed) stack maxStack (value c) handed
    | .onlyWithout => (∃ c, Example H load false none none (models c) (H.HoldsMoved load none allowed stack (value c) handed) stack maxStack (value c) handed) ∧ (∃ c i, Example H load true none (some i) (models c) (H.HoldsMoved load (some i) allowed stack (value c) handed) stack maxStack (value c) handed) ∧
        ¬ ∃ c, Example H load true none none (models c) allowed stack maxStack (value c) handed
    | .never => (∀ c x m e, allowed { x with replies := [] } m → value c x m e → ¬ e.Is none) ∧ ∃ c i, Example H load true none (some i) (models c) (H.HoldsMoved load (some i) allowed stack (value c) handed) stack maxStack (value c) handed
  leaves : ∀ i, ∃ c, Example H load false none (some i) (models c) (H.HoldsMoved load (some i) allowed stack (value c) handed) stack maxStack (value c) handed
  pointers : ∀ k a, H.assumed[k]? = some a → a.entry.pointer = true → ∃ c e, Example H load false (some k) e (models c) (H.HoldsMoved load e allowed stack (value c) handed) stack maxStack (value c) handed
  /-- Where a register jump lands in own code, or the run is stated in pieces, the number of steps can't be named. -/
  uncounted : ((H.lands.isEmpty && !H.inPieces) || steps.isNone) = true := by rfl
  /-- Each covered call either arrives at the trap or doesn't, and the model says which. -/
  exact : ∀ c, H.TrapsExact allowed (value c) := by intro _; trivial
  works : ∀ c, load.All fun base => WorksJoint H (models c) base allowed stack steps (value c) handed
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
