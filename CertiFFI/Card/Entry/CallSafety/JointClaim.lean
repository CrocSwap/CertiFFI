/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.WorksVars
import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere
import CertiFFI.Card.Entry.CallSafety.LibraryC
import CertiFFI.Card.Entry.CallSafety.JumpForm
import CertiFFI.Card.Entry.CallSafety.WorksVector
import CertiFFI.Card.Entry.CallSafety.WorksStructs
import CertiFFI.Card.Entry.CallSafety.WorksLists
/-! # One claim for all abilities. Definitions only; the form, nothing is proved here.
Every part can be left out. What is left out is an empty list, `none` or `false`, and adds no condition and no exception to the claim.

FIVE RULES OF THE FORM
1. A model gets numbers and contents (`Seen`, `Held`), never the state. So it can't look at the guard, at a variable that nobody named, or at the library's memory.
2. All memory is ONE list of areas, computed from the call: stack, structs, arrays, slot and guard, tables, variables, arrays of structs, the texts behind their fields, the nodes of lists, in this order. A new kind of memory gets a field in `Held` and `Left`,
   a function that gives its areas, and one line each in `given`, `allAreas` and `Left.Holds`.
3. A called function has ONE record, `Described`, in the words of a proved one; how it is reached and what it may do besides stands in `Assumption`. An ability that is not there yet is a
   type with one constructor (`Outside`), not a field that one could fill halfway.
4. The end is stated in ONE place, `Ends`: for EVERY return that a called function can come to, and at least one comes, again at each call.
5. The calls and what came back are ONE list, `History`. What depends on the way so far (the list of calls, later the bytes that a run may write) is a function of it.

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
`float`: besides, arguments of these widths (32 or 64) stand in v0, v1, ..., and with `some w` the result in the low `w` bits of v0. Then FPCR = 0 at the call and at the return. -/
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
/-- What came back from a listed call: which assumption, x0 and x1, and the lower half of v0. `errno`: its value at that return, if our own function works with `errno` (then it could read it there), otherwise `none`. -/
structure Reply where (number : Nat) (x0 x1 : BitVec 64) (v0 : BitVec 64) (errno : Option (BitVec 32))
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
/-- ROOM: a block of new memory that a function hands out, and its contents; `none`: nothing is said about this byte. -/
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
/-- Only a text that is read, without a limit. -/
def nullableSound (arrays : List ArrayArg) (nullable : List Nat) : Bool := nullable.all fun i => match arrays[i]? with
  | some a => a.use == .read && (match a.length with | .upTo _ none => true | _ => false) | none => false

/-! ## 3. Functions that are assumed -/
/-- `bytes u`: the memory that belongs to the called functions themselves in the state `u`: the C library's, and that of an allocator of the program. `errno`: its address. ROOM for new memory: `given u p m`: a block of `m` bytes is
given out at `p`, with ALL its bytes (`m` is chosen by the library); `whole`: fixed for the run: the library's bytes at the start, and every block that the caller handed over. The claim is about all of them, and "for all" stands AFTER
"for all start states": glibc keeps no list of its blocks from mmap, so two runs can have the same bytes and other blocks, and one `Own` for both would be false for it. -/
structure Own where
  bytes : State → BitVec 64 → Prop
  errno : BitVec 64
  given : State → BitVec 64 → Nat → Prop
  whole : BitVec 64 → Prop
  /-- `comes v t`: a call with system calls that begins in `v` can come back in `t`. ANY relation: the claim is about every one that keeps the description. It says nothing about the machine: that the real returns are among
  these is a premise of the theorem about interrupted runs not of this claim. -/
  comes : State → State → Prop
/-- What a called function may do outside of our memory. `quiet`: no system call. `system`: it may make system calls, but hands out no block of memory and takes none back; the library may get new memory for ITSELF. ROOM: blocks will be arguments
of `system`, so nobody can write "new memory, but no system call". -/
inductive Outside | quiet | system  deriving DecidableEq
def Own.Same (own : Own) (u v : State) : Prop := (∀ q, own.bytes u q ↔ own.bytes v q) ∧ ∀ p m, own.given u p m ↔ own.given v p m
/-- `quiet`: the same in all states. With `system` it is `Rooted`: both depend only on what stands in these bytes, WITHOUT the four of `errno`. (With them, nothing would say which bytes are the library's after a call that sets `errno`, and such a
description could contradict itself.) That the value of `errno` doesn't change which bytes belong to the library is a premise about the real library. -/
def Own.Rooted (own : Own) : Prop := ∀ u v, (∀ q, own.bytes u q → ¬ Claim.bytes own.errno 4 q → memory v q = memory u q) → own.Same u v
def Own.Lasting (own : Own) : Outside → Prop | .quiet => ∀ u v, own.Same u v | .system => own.Rooted
/-- The start. No block is handed over, so `whole` is the library's memory. -/
def Own.Starts (own : Own) (s : State) : Outside → Prop | .quiet | .system => ∀ q, own.whole q ↔ own.bytes s q
/-- What the library can't take away from us: everything outside its memory, and `errno`. FOR `system`: from the start to a call it stays so; for ONE call from `v` it is everything outside `own.bytes v`, without the block that the call takes back. -/
def Own.leaves (own : Own) (q : BitVec 64) : Prop := ¬ own.whole q ∨ Claim.bytes own.errno 4 q
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf) in
/-- FOR `system`: what was ours ALL the time from `s` to `t` is still ordinary memory and can still be written. The page tables may be others. It says nothing about rights that are gained, or about other memory. -/
structure StaysFor (P : BitVec 64 → Prop) (s t : State) : Prop where
  normal : ∀ q, P q → NormalLeaf (seeReset s) q → NormalLeaf (seeReset t) q
  write : ∀ b n, (∀ j < n, P (b + BitVec.ofNat 64 j)) → StoreAccess s b n → StoreAccess t b n
/-- What stays of the access to memory. `quiet`: the page tables are the same. `system`: Linux may have changed them, and what was ours can still be used. -/
def Stays : Outside → (BitVec 64 → Prop) → State → State → Prop | .quiet, _, s, t => Walks (seeReset s) (seeReset t) | .system, P, s, t => StaysFor P s t
open IsaWitness.Release.Export.KitMem (Untagged) in
/-- `atState`, with this sentence in the place of the page tables. The end is compared with the start, and a new page is there only at the end. -/
def atEnd (o : Outside) (P : BitVec 64 → Prop) (s : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes) (t : State) : Prop :=
  Stays o P s t ∧ t.regs.gpr = g ∧ t.regs.SP_EL0 = sp ∧ flagsMatch fl t ∧ ∀ q, Untagged q → IsaWitness.Std.Translate.el0ReadByte? (seeReset t) q = V q
/-- Blocks (address, size) that a call from `v` to `t` hands out, and addresses that it takes back. -/
def Outside.handsOut : Outside → State → State → List (BitVec 64 × Nat) | .quiet, _, _ | .system, _, _ => []
def Outside.takesBack : Outside → State → State → List (BitVec 64) | .quiet, _, _ | .system, _, _ => []
/-- What a model may say of new blocks: there is none. -/
def Outside.Allows : Outside → List Fresh → Prop | .quiet, l | .system, l => l = []
/-- What two functions together may do. -/
def Outside.join : Outside → Outside → Outside | .quiet, .quiet => .quiet | _, _ => .system
/-- From `s` to `t` over user instructions, none of which starts in a state of `avoid`, and over calls with system calls, each of which comes back as `comes` says. -/
inductive Own.Passed (own : Own) (avoid : State → Prop) (s : State) : State → Prop
  | start : Own.Passed own avoid s s
  | on {n : Nat} {a b : State} : Own.Passed own avoid s a → Library.Way avoid n a b → Own.Passed own avoid s b
  | back {v t : State} : Own.Passed own avoid s v → own.comes v t → Own.Passed own avoid s t
/-- The way from `s` to `t`, `n` instructions with `quiet`; with `system` nobody counts them. The only place where `Outside` decides what a run may contain. -/
def Passes : Outside → Own → (State → Prop) → Nat → State → State → Prop | .quiet, _ => Library.Way | .system, own => fun avoid _ => own.Passed avoid

/-- Where an assumed function starts: at a distance from the load address (the function, or the stub through which the program calls it), or where a pointer leads. -/
inductive Entry | at_ (distance : Nat) | behind (pointer : Place)  deriving DecidableEq
def Entry.start (base : BitVec 64) (s : State) : Entry → BitVec 64 | .at_ d => base + BitVec.ofNat 64 d | .behind p => p.address s
def Entry.pointer : Entry → Bool | .at_ _ => false | .behind _ => true

/-- `errno` belongs to the library's memory, stands at a multiple of 4, and can be read and written. -/
def ErrnoGiven (own : Own) (E : Env) (s : State) : (e : Bool) → Errno e → Prop
  | false, _ => True
  | true, x => own.errno ≠ 0 ∧ own.errno.toNat + 4 ≤ 2^55 ∧ own.errno.toNat % 4 = 0 ∧ (∀ i < 4, own.bytes s (own.errno + BitVec.ofNat 64 i)) ∧ Access.ReadGrant s own.errno 4 ∧ Access.WriteGrant E s own.errno 4 ∧ Errno.Holds (memory s) own.errno true x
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
/-- A RELATION: the answers that are allowed. So a function that may answer NULL or a block, or that has a memory of its own, can be described. For a function that computes one answer: `exactly`. -/
abbrev Described.Model (d : Described) : Type := Seen d.floats → Held d.blocks d.arrays d.vars d.errno d.coded → Gives d.answer d.float d.blocks d.arrays d.vars d.errno → Prop
def exactly {α β γ : Type} (f : α → β → γ) : α → β → γ → Prop := fun a b c => c = f a b
def Described.usesFloat (d : Described) : Bool := d.fpcr || !d.floats.isEmpty || d.float.isSome
def Described.areas (d : Described) (base : BitVec 64) (v : State) (m : Held d.blocks d.arrays d.vars d.errno d.coded) : List Area :=
  Memory.areas v d.blocks m.blocks ++ arrayAreas v d.arrays m.arrays ++ codedAreas v d.coded m.coded ++ variableAreas base d.vars
/-- The described memory is there, and contains `m`. -/
def Described.Finds (d : Described) (base : BitVec 64) (own : Own) (E : Env) (v : State) (m : Held d.blocks d.arrays d.vars d.errno d.coded) : Prop :=
  All E v d.blocks m.blocks ∧ Supplies d.nullable E v d.arrays m.arrays ∧ CodedAll v d.coded m.coded ∧ VariablesGiven base E v d.vars m.vars ∧ ErrnoGiven own E v d.errno m.errno ∧ d.allowed (seen d.floats v) m
/-- `contractOf`, with variables, d registers and the library's memory. All areas lie apart. `library`: our function calls something that may change the library's memory; then no area of ANY call lies in that memory. Whoever calls OWES all of `Owes`: it is proved at each call, never assumed. -/
def Described.contract (d : Described) (value : d.Model) (o : Outside) (library : Bool) (base : BitVec 64) (own : Own) : Library.Contract where
  Owes room E v := (∀ w ∈ d.inputs, w.ok v.regs.gpr) ∧ (d.usesFloat = true → v.regs.FPCR = 0#64) ∧ ∃ m, d.Finds base own E v m ∧
    ApartAll [] (⟨true, below v room, room⟩ :: d.areas base v m) ∧
    (library = true → ∀ a ∈ (⟨true, below v room, room⟩ : Area) :: d.areas base v m, ∀ q, bytes a.start a.size q → ¬ own.bytes v q)
  Changes v q := (d.library = true ∧ own.bytes v q) ∨ ∃ E m, d.Finds base own E v m ∧ ∃ a ∈ d.areas base v m, a.written = true ∧ bytes a.start a.size q
  Gives v t := (d.usesFloat = true → t.regs.FPCR = 0#64) ∧ ∀ E m, d.Finds base own E v m → ∃ out, value (seen d.floats v) m out ∧ o.Allows out.fresh ∧
    d.answer.Holds v t.regs.gpr out.result (lengths d.arrays m.arrays) ∧ FloatResult.Holds t _ out.float ∧ out.left.Holds base own.errno v (memory t) m

/-- THE LIST of the C library functions with a reviewed contract (LibraryC.lean). A header names one of them; nobody can write a name beside another contract. -/
inductive Known | strlen | strcmp | strchr | memcmp | memmove | memcpy | memset | errnoLocation  deriving DecidableEq
def Known.contract (own : Own) : Known → Library.Contract := fun f => ⟨fun room E v => (at_ v f).Owes room E v, fun v => (at_ v f).Changes v, fun v t => (at_ v f).Gives v t⟩
where
  /-- The library's bytes are those of the moment of the call. -/
  at_ (v : State) : Known → Library.Contract
  | .strlen => Library.C.strlen (own.bytes v) | .strcmp => Library.C.strcmp (own.bytes v) | .strchr => Library.C.strchr (own.bytes v) | .memcmp => Library.C.memcmp (own.bytes v)
  | .memmove => Library.C.memmove (own.bytes v) | .memcpy => Library.C.memcpy (own.bytes v) | .memset => Library.C.memset (own.bytes v) | .errnoLocation => Library.C.errnoLocation (own.bytes v) own.errno
/-- How many of x0, x1, ... are its arguments. -/
def Known.arguments : Known → Nat | .strlen => 1 | .strcmp | .strchr => 2 | .errnoLocation => 0 | _ => 3
/-- What the list of calls tells of a call: for each function a type of its own. Today the numbers in x0, x1, ... (`none`: the claim does not tell it, for example the address of a local). ROOM: for a function that prints or opens a file the TEXT, as
it stood at the call. -/
def Known.Words : Known → Type := fun _ => List (Option (BitVec 64))
def Known.Asks (v : State) (f : Known) (ws : f.Words) : Prop :=
  List.length (α := Option (BitVec 64)) ws = f.arguments ∧ ∀ (r : Nat) (x : BitVec 64), (show List (Option (BitVec 64)) from ws)[r]? = some (some x) → Claim.arg 64 v r = x
/-- What is assumed: a contract from the list, or an own description. -/
inductive Says | library (name : Known) | described (d : Described)
def Says.Model : Says → Type | .library .. => Unit | .described d => d.Model
def Says.contract (o : Outside) (library : Bool) (base : BitVec 64) (own : Own) : (w : Says) → w.Model → Library.Contract
  | .library f, _ => f.contract own
  | .described d, m => d.contract m o library base own
def Says.described? : Says → Bool | .library .. => false | .described _ => true
def Says.library? : Says → Bool | .library .. => true | .described d => d.library
def Says.usesFloat : Says → Bool | .library .. => false | .described d => d.usesFloat
/-- The same contents where the function READS. What stands in memory that it only fills is not known. -/
def SameBlocks : (bs : List Block) → Ins bs → Ins bs → Prop
  | [], _, _ => True | b :: bs, x, y => (match b.use.reads with | true => x.1 = y.1 | false => (OrNull.option b.null x.1).isSome = (OrNull.option b.null y.1).isSome) ∧ SameBlocks bs x.2 y.2
def SameArrays : (as_ : List ArrayArg) → Rows as_ → Rows as_ → Prop
  | [], _, _ => True | a :: more, x, y => (match a.use.reads with | true => x.1 = y.1 | false => x.1.length = y.1.length) ∧ SameArrays more x.2 y.2
/-- What a listed call says of its arguments: for the C library see `Known.Words`; otherwise the numbers that the description names (`inputs`), the d registers, and the
contents of the described memory AT THAT MOMENT, not only pointers. -/
def Says.Words : Says → Type | .library f => f.Words | .described d => List Nat × Floats d.floats × Held d.blocks d.arrays d.vars d.errno d.coded
def Says.Asks (base : BitVec 64) (own : Own) (E : Env) (v : State) : (w : Says) → w.Words → Prop
  | .library f, ws => f.Asks v ws
  | .described d, ws => ws.1 = d.inputs.map (fun w => ((Claim.reg 64 v.regs.gpr w.reg).extractLsb' w.low w.bits).toNat) ∧ ws.2.1 = floatsOf v 0 d.floats ∧
      ∃ m, d.Finds base own E v m ∧ SameBlocks d.blocks m.blocks ws.2.2.blocks ∧ SameArrays d.arrays m.arrays ws.2.2.arrays ∧ m.vars = ws.2.2.vars ∧ m.errno = ws.2.2.errno ∧ m.coded = ws.2.2.coded

/-- How we reach an assumed function: by a call; by a jump with which our function ends (`last`: x30 is our own return address); or by a jump with which a KNOWN function ends that we have called (`inner`: a jump by its step, a call by its
return, for x30 leads back into known code). -/
inductive How | call | inner | last  deriving DecidableEq
def How.jump : How → Bool | .call => false | _ => true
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
def Assumption.places (a : Assumption) : How → List Nat | .call => a.calls | .inner => a.inner | .last => a.jumps
def Assumption.everywhere (a : Assumption) : List Nat := a.calls ++ a.inner ++ a.jumps
def Models : List Assumption → Type | [] => Unit | a :: more => a.says.Model × Models more
def Each (P : (a : Assumption) → a.says.Model → Prop) : (l : List Assumption) → Models l → Prop | [], _ => True | a :: more, m => P a m.1 ∧ Each P more m.2
def Nth (P : (a : Assumption) → a.says.Model → Prop) : (l : List Assumption) → Models l → Nat → Prop
  | [], _, _ => False | a :: _, m, 0 => P a m.1 | _ :: more, m, k + 1 => Nth P more m.2 k

/-- What an assumption has to know of our function. `signs`: it signs its return address. `library`: some called function may change the library's memory. `outside`: what all called functions together may do, for other calls lie on the way to this one. -/
structure Caller where (signs : Bool) (vectors : Vectors) (library : Bool) (outside : Outside)
/-- The contract, with the registers in `keeps`, and with what a caller that works with vector registers needs besides: they stay usable, and with `float` FPCR stays as it is.
`Library.Back` says none of this. -/
def Assumption.contract (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) : Library.Contract :=
  let c := a.says.contract a.outside us.library base own value
  { c with Gives := fun v t => c.Gives v t ∧ (∀ r ∈ a.keeps, ∀ h : r < 31, t.regs.gpr[r] = v.regs.gpr[r]) ∧
      match us.vectors with | .kept => True | w => (Simd.Enabled v → Simd.Enabled t) ∧ (w.Control v → w.Control t) }

/-- The first state in the called function. -/
def There (E : Env) : Entry → (jump : Bool) → (target : BitVec 64) → State → Prop
  | .at_ _, _, target, v => At E target v
  | .behind _, false, target, v => Through.Landed E target v
  | .behind _, true, target, v => Through.LandedByJump E target v
/-- The step into the called function: `BL`, `BLR`, or as the last step `B`, `BR`. -/
def Goes (E : Env) : Entry → (jump : Bool) → (target : BitVec 64) → State → State → Prop
  | .at_ _, false, target, u, v => Library.Calls E target u v
  | .behind _, false, target, u, v => Through.Calls E target u v
  | .at_ _, true, target, u, v => Run E 1 u v ∧ At E target v ∧ v.regs.gpr = u.regs.gpr
  | .behind _, true, target, u, v => Through.Jumps E target u v
/-- Our function really comes to this place, without having returned before, and goes into the called function. -/
def Comes (o : Outside) (own : Own) (E : Env) (s : State) (e : Entry) (how : How) (pc target : BitVec 64) (v : State) : Prop :=
  ∃ k u, Passes o own (Library.Home E s) k s u ∧ At E pc u ∧ Goes E e how.jump target u v ∧ Stays o own.leaves s v

/-- What our function owes besides the contract, and proves. `home`: at a call, and at an inner jump, x30 leads back into known code. At the last jump x30 is our own return address again and the stack pointer is that of our entry, so the
return of the called function is ours; the words of a call can never hold there, for no known code stands at `E.ret`. -/
structure Owed (E : Env) (s : State) (e : Entry) (how : How) (target : BitVec 64) (room : Nat) (v : State) : Prop where
  there : There E e how.jump target v
  home : match how with | .last => v.regs.gpr[30] = E.ret ∧ v.regs.SP_EL0 = s.regs.SP_EL0 | _ => ∃ w, E.code v.regs.gpr[30] w
  stack : ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 room) room
  aligned : v.regs.SP_EL0.toNat % 16 = 0
/-- No library, and no call that comes back. -/
def Own.none : Own := ⟨fun _ _ => False, 0, fun _ _ _ => False, fun _ => False, fun _ _ => False⟩
/-- `t` is a return of the call that began in `v`. `quiet`: the first one on its way, over user instructions. `system`: one that `own.comes` allows. -/
def Returns (o : Outside) (E : Env) (v t : State) (own : Own := .none) : Prop := match o with
  | .quiet => Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ ∃ n, Library.Way (Library.Until E v) n v t
  | .system => Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ own.comes v t
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf) in
open IsaWitness.Release.Export.KitMem (Untagged) in
/-- `Library.Back` for a call with system calls. NOT said: that the page tables or any access rights are the same, only that what we could use we still can; what stands in memory that could not be read at the call. -/
structure BackSystem (c : Library.Contract) (E : Env) (room : Nat) (v t : State) (own : Own) : Prop where
  stays : StaysFor (fun q => ¬ own.bytes v q ∨ Claim.bytes own.errno 4 q) v t
  sp : t.regs.SP_EL0 = v.regs.SP_EL0
  saved : ∀ j (h : j < 31), 19 ≤ j → j ≠ 30 → t.regs.gpr[j] = v.regs.gpr[j]
  float : Library.LowFloats v t
  same : ∀ q, Untagged q → (memory v q).isSome = true → ¬ c.Changes v q → ¬ Library.Stack room v q → memory t q = memory v q
  /-- The library's memory grows only by bytes that nobody could use before. -/
  grows : ∀ q, own.bytes t q → own.bytes v q ∨ (memory v q = Option.none ∧ ¬ NormalLeaf (seeReset v) q)
  gives : c.Gives v t
/-- What holds at a return: the calling convention and the contract. `signs`: our function checks its signed return address after the call, so the signing key and its settings must still be there. A user program can't write
these registers, and there is no system call; but of a function that nobody knows it has to be ASSUMED. At the last jump our own check is already over. With `system`: `BackSystem`, and of `SameKey` only the key, its switches, features and
traps (`kernelLocs`), for Linux may give the process another address-space number in TTBR0_EL1. -/
def Kept (o : Outside) (signs : Bool) (how : How) (c : Library.Contract) (E : Env) (room : Nat) (v t : State) (own : Own := .none) : Prop := match o, how with
  | .quiet, .last => Through.BackHome c E room v t | .quiet, _ => Library.Back c E room v t ∧ (signs = true → Pac.SameKey v t)
  | .system, .last => BackSystem c E room v t own | .system, _ => At E v.regs.gpr[30] t ∧ BackSystem c E room v t own ∧ (signs = true → IsaWitness.Std.Agree Pac.kernelLocs (seeReset v).regs (seeReset t).regs)
/-- AT LEAST ONE return comes, and EACH return that can come is as the contract says. -/
def Behaves (o : Outside) (signs : Bool) (how : How) (c : Library.Contract) (E : Env) (room : Nat) (v : State) (own : Own := .none) : Prop := (∃ t, Returns o E v t own) ∧ ∀ t, Returns o E v t own → Kept o signs how c E room v t own

/-- THE ASSUMPTION about one function, for the call of our function that begins in `s`: if there is an address (a pointer can be NULL), there stands code, behind a pointer it is not ours, and every call or jump that our
function really makes, and for which it has supplied what the contract asks, goes as the contract says. -/
def Assumption.Holds (a : Assumption) (value : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (E : Env) (s : State) (fs : List Code) : Prop :=
  let target := a.entry.start base s
  target ≠ 0#64 → (∃ i, E.code target i) ∧ (a.entry.pointer = true → Through.Apart target fs) ∧
    ∀ how, ∀ d ∈ a.places how, ∀ v, Comes us.outside own E s a.entry how (base + BitVec.ofNat 64 d) target v → Owed E s a.entry how target a.room v →
      (a.contract value us base own).Owes a.room E v → Behaves a.outside us.signs how (a.contract value us base own) E a.room v own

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
variable (H : Header)
/-- Does an assumed function perhaps change the memory of the C library? Computed, not chosen. -/
def Header.library : Bool := H.assumed.any (·.says.library?)

def Header.outside : Outside := (H.assumed.map (·.outside)).foldr Outside.join .quiet
/-- May a called function make a system call? -/
def Header.enters : Bool := H.outside != .quiet
def Header.caller : Caller := ⟨H.signs, H.vectors, H.library, H.outside⟩
/-- Does it end with a jump into another function? Then nobody gives back x30: the calling convention doesn't promise it. -/
def Header.endsByJump : Bool := H.assumed.any fun a => !a.jumps.isEmpty
/-- All tables: those of the file, and the places that the loader has filled. -/
def Header.tables (base : BitVec 64) : List Constant := H.links.map (fun l => ⟨l.1, bytes8 (base + BitVec.ofNat 64 l.2)⟩) ++ H.data

abbrev Header.Held : Type := Joint.Held H.blocks H.arrays H.vars H.errno H.coded H.structs H.lists
abbrev Header.Left : Type := Joint.Left H.blocks H.arrays H.vars H.errno H.structs H.lists
abbrev Header.Seen : Type := Joint.Seen H.vectors.args
abbrev Header.seen (s : State) (replies : List Reply := []) : H.Seen := Joint.seen H.vectors.args s replies
/-- How a call ends, by the model. `asks`: not yet; the next listed call is this one. So a model with a list of calls is a rule: given what came back so far, it names the next call or the end. -/
inductive End where
  | returns (gives : Gives H.answer H.vectors.result H.blocks H.arrays H.vars H.errno H.structs H.lists) (nodes : List (Option Nat) := [])
  | leaves (i : Fin H.exits.length) (said : H.exits[i].said.Value) (left : H.Left)
  | asks (k : Fin H.assumed.length) (words : H.assumed[k].says.Words)
/-- Which end: `none` is the return, `some i` the exit `i`. -/
def End.Is {H : Header} : End H → Option (Fin H.exits.length) → Prop | .returns _ _, none => True | .leaves i .., some j => i = j | _, _ => False

/-! ## 5. The guard: any place, any value -/
def Hidden : Option Nat → Type | none => Unit | some _ => BitVec 64 × BitVec 64
/-- Slot and guard, counted from address 0, for the guard belongs to another file. -/
def guardData (base : BitVec 64) : (slot : Option Nat) → Hidden slot → List Constant | none, _ => [] | some slot, h => guardedData base slot h.1 h.2 []
def GuardGiven (base : BitVec 64) (s : State) : (slot : Option Nat) → Hidden slot → Prop
  | none, _ => True | some slot, h => h.1.toNat % 8 = 0 ∧ FileData s 0 (guardedData base slot h.1 h.2 [])

/-! ## 6. What the caller supplies -/
def Header.given (base : BitVec 64) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) : Prop :=
  FileData s base (H.tables base) ∧ (∀ p ∈ H.points, p.1.address s = base + BitVec.ofNat 64 p.2) ∧ GuardGiven base s H.guard h ∧ H.vectors.Control s ∧ (∀ w ∈ H.inputs, w.ok s.regs.gpr) ∧
    All E s H.blocks m.blocks ∧ Supplies H.nullable E s H.arrays m.arrays ∧ CodedAll s H.coded m.coded ∧ VariablesGiven base E s H.vars m.vars ∧ ErrnoGiven own E s H.errno m.errno ∧ AllStructs E s H.structs m.structs ∧ AllLists E s H.lists m.lists
def Header.argumentAreas (s : State) (m : H.Held) : List Area := areas s H.blocks m.blocks ++ arrayAreas s H.arrays m.arrays ++ codedAreas s H.coded m.coded
/-- The arrays of structs, and behind them one area for each text: how many there are depends on the call, so they are the end of the list. -/
def Header.structAreas (s : State) (m : H.Held) : List Area := Memory.structAreas s H.structs m.structs ++ Memory.textAreas s H.structs m.structs
/-- Positions for `meet`: 0 is the stack, then the structs, then the arrays. The rest stands behind them, and `meet` names none of it. -/
def Header.allAreas (base : BitVec 64) (s : State) (h : Hidden H.guard) (n : Nat) (m : H.Held) : List Area :=
  ⟨true, below s n, n⟩ :: (H.argumentAreas s m ++ (constantAreas 0 (guardData base H.guard h) ++ constantAreas base (H.tables base)) ++ variableAreas base H.vars ++ H.structAreas s m ++ listAreas s H.lists m.lists)
/-- With `errno`, if our own function works with it. It is the only piece of the library's memory that our own steps may touch. -/
def Header.errnoArea (own : Own) : List Area := match H.errno with | false => [] | true => [⟨true, own.errno, 4⟩]
/-- None of these areas lies in the memory of the C library. -/
def AwayFrom (own : Own) (all : List Area) : Prop := ∀ a ∈ all, ∀ q, bytes a.start a.size q → ¬ own.whole q
/-- Every byte in no written area is as before, but for the library's memory, if one is called. With system calls only for bytes that could be read at the start. -/
def Others (o : Outside) (library : Bool) (own : Own) (s : State) (all : List Area) (V : Bytes) : Prop :=
  match o, library with
  | .system, l => ∀ q, (memory s q).isSome = true → (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → (l = true → ¬ own.whole q) → V q = memory s q
  | .quiet, false => OthersUnchanged s all V
  | .quiet, true => ∀ q, (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → ¬ own.whole q → V q = memory s q

/-! ## 7. How a run ends: the only place -/
/-- One call that has been made: which assumption, the first state in the called function, and its return. -/
structure Call where (number : Nat) (first back : State)
/-- The latest one first. -/
abbrev History := List Call
/-- A certified run with its record. -/
def OwnRun (vectors : Bool) (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (n : Nat) (s t : State) : Prop :=
  match vectors with | false => Run E n s t ∧ Recorded plan E scope n s t | true => SimdRecord.Log plan E scope n s t
/-- What the run has to know of an assumed function. -/
structure Far where (own : Own) (outside : Outside) (entry : Entry) (target : BitVec 64) (places : How → List (BitVec 64))

/-- WHATEVER THE CALLED FUNCTIONS ANSWER, our function comes to an end where `Done` holds. `own`: a certified run of our own code. `far`: a call, or a jump with which a known function ends; at least one return comes, and after EACH return that can come it goes on
so. `last`: a jump; each return of the called function is our end. Of a called function only the two ends are known. `top` is the stack pointer at our entry. Each call stands at one of the places
that the header names for it. `env` (with the bytes that may be written at all) and `scope` (the bytes that our own steps may touch) are functions of the calls so far; today both are constant. If one way of a called function never comes back,
the claim says nothing about that run from there on. -/
inductive Sure (vectors : Bool) (plan : AccessPlan) (env : History → Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (top : BitVec 64) (Done : History → State → Prop) : History → State → Prop
  | done {h : History} {s : State} : Done h s → Sure vectors plan env scope fars top Done h s
  | own {h : History} {n : Nat} {s t : State} : OwnRun vectors plan (env h) (scope h) n s t → Sure vectors plan env scope fars top Done h t → Sure vectors plan env scope fars top Done h s
  | far {h : History} {k : Nat} {f : Far} {how : How} {s v : State} : fars[k]? = some f → how ≠ .last → s.regs._PC ∈ f.places how → Goes (env h) f.entry how.jump f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0.toNat < top.toNat → (∃ t, Returns f.outside (env h) v t f.own) → (∀ t, Returns f.outside (env h) v t f.own → Sure vectors plan env scope fars top Done (⟨k, v, t⟩ :: h) t) →
      Sure vectors plan env scope fars top Done h s
  | last {h : History} {k : Nat} {f : Far} {s v : State} : fars[k]? = some f → s.regs._PC ∈ f.places .last → Goes (env h) f.entry true f.target s v → (f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) →
      v.regs.SP_EL0 = top → v.regs.gpr[30] = (env h).ret → (∃ t, Returns f.outside (env h) v t f.own) → (∀ t, Returns f.outside (env h) v t f.own → Done (⟨k, v, t⟩ :: h) t) →
      Sure vectors plan env scope fars top Done h s

/-- Without assumed functions and exits: `Ended`, or `VectorEnded` if it works with vector registers, the ends of today. Otherwise `Sure`, and the number of steps can't be named. -/
def Ends (vectors : Bool) (fars : List Far) (exits : Bool) (steps : Option Nat) (plan : AccessPlan) (env : History → Env) (s : State) (scope : History → BitVec 64 → Prop)
    (Done : (full : Bool) → History → State → Prop) : Prop :=
  match fars, exits, vectors, steps with
  | [], false, false, steps => Ended steps plan (env []) s (scope []) (Done false [])
  | [], false, true, steps => VectorEnded steps plan (env []) s (scope []) (Done false [])
  | fars, _, vectors, none => (vectors = true → Simd.Enabled s) → (env []).ret.toNat < 2^55 → s.regs.gpr[30] = (env []).ret →
      Sure vectors plan env scope fars s.regs.SP_EL0 (fun h t => (vectors = true → Simd.Enabled t) ∧ Done true h t) [] s
  | _, _, _, some _ => False

def Assumption.far (base : BitVec 64) (own : Own) (s : State) (a : Assumption) : Far :=
  ⟨own, a.outside, a.entry, a.entry.start base s, fun how => (a.places how).map (base + BitVec.ofNat 64 ·)⟩
/-- The blocks that our function owns after the calls `h`: what they handed out, without what they took back. -/
def Header.mine : History → List (BitVec 64 × Nat)
  | [] => []
  | c :: h => match H.assumed[c.number]? with
    | some a => a.outside.handsOut c.first c.back ++ (Header.mine h).filter fun b => !(a.outside.takesBack c.first c.back).contains b.1
    | none => Header.mine h
/-- The bytes that our own steps may touch: the described areas, and the blocks owned at this moment. -/
def Header.scope (all : List Area) (h : History) : BitVec 64 → Prop := match H.mine h with | [] => InAreas all | bs => InAreas (all ++ bs.map fun b => ⟨true, b.1, b.2⟩)

/-! ## 8. The claim -/
/-- No exit lies inside a function that Lean knows, and it is no assumed function. -/
def ExitsOutside (base : BitVec 64) : Prop := ∀ e ∈ H.exits, (∀ c ∈ H.code base :: H.reaches base, Layout.outside c.pc c.text (e.start base) = true) ∧ ∀ a ∈ H.assumed, a.entry ≠ .at_ e.distance
/-- All premises of one call, with the assumptions. -/
def Header.Premises (models : Models H.assumed) (base : BitVec 64) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat)
    (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) : Prop :=
  let n := stack (H.seen s) m
  let ours := H.allAreas base s h n m
  (H.signs = true → CanSign s) ∧ Each (fun a k => a.Holds k H.caller base own E s (H.code base :: H.reaches base)) H.assumed models ∧ (∀ e ∈ H.exits, ∃ w, E.code (e.start base) w) ∧
    H.given base E s own h m ∧ allowed (H.seen s) m ∧ (n ≠ 0 → StackGiven n E s) ∧ ApartAll H.meet (ours ++ H.errnoArea own) ∧ ((H.library || H.errno || H.enters) = true → own.Lasting H.outside ∧ own.Starts s H.outside) ∧ ((H.library || H.enters) = true → AwayFrom own ours)

/-- The value of `errno` in a state; `none` if our function doesn't work with it, or if it can't be read there. -/
def errnoIn (e : Bool) (own : Own) (t : State) : Option (BitVec 32) := match e with
  | false => none
  | true => if ((List.range 4).all fun i => (memory t (own.errno + BitVec.ofNat 64 i)).isSome) = true then some (number (memory t) own.errno 4) else none
/-- What came back from the listed calls, the first one first. By recursion on the history, so each call adds one step and nothing is computed twice. -/
def repliesOf (e : Bool) (own : Own) (l : List Nat) : History → List Reply
  | [] => []
  | c :: h => if c.number ∈ l then repliesOf e own l h ++ [⟨c.number, c.back.regs.gpr[0], c.back.regs.gpr[1], lane c.back 0 64, errnoIn e own c.back⟩] else repliesOf e own l h
def Header.replies (own : Own) (h : History) : List Reply := match H.listed with | [] => [] | l => repliesOf H.errno own l h
/-- This call is the one that the model names: the same function, and at that moment these arguments and contents. -/
def Header.Asked (base : BitVec 64) (own : Own) (E : Env) (c : Call) (k : Fin H.assumed.length) (words : H.assumed[k].says.Words) : Prop :=
  c.number = k ∧ H.assumed[k].says.Asks base own E c.first words
/-- The listed calls are exactly those that the model names, in this order: the latest call is the one that it names after the answers before it, and so on back to the first. -/
def Header.FollowsAll (base : BitVec 64) (own : Own) (E : Env) (value : H.Seen → H.Held → End H → Prop) (s : State) (m : H.Held) : History → Prop
  | [] => True
  | c :: h => FollowsAll base own E value s m h ∧
      (c.number ∈ H.listed → ∃ k words, value (H.seen s (repliesOf H.errno own H.listed h)) m (.asks k words) ∧ H.Asked base own E c k words)
def Header.Follows (base : BitVec 64) (own : Own) (E : Env) (value : H.Seen → H.Held → End H → Prop) (s : State) (m : H.Held) (h : History) : Prop :=
  match H.listed with | [] => True | _ => H.FollowsAll base own E value s m h

/-- Where our function is at its end: back at its caller, or at the exit that the model names, whose first instruction has not run. -/
def Header.Arrives (base : BitVec 64) (E : Env) (s t : State) : End H → Prop
  | .returns _ _ => t.regs._PC = E.ret ∧ Library.LowFloats s t | .leaves i .. => At E (H.exits[i].start base) t | .asks .. => False
/-- The registers from x`kept` on; without x30 if the function ends with a jump, and `check` prints that. -/
def Header.Keeps (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  match H.endsByJump with | false => KeptAbi H.free18 H.kept s g | true => ∀ j (h : j < 31), H.kept ≤ j → j ≠ 30 → (H.free18 = true → j ≠ 18) → g[j] = s.regs.gpr[j]
/-- What holds there. -/
def Header.Holds (base : BitVec 64) (s : State) (own : Own) (m : H.Held) (n : Nat) (all : List Area) (t : State) : End H → Prop
  | .returns r nodes => H.outside.Allows r.fresh ∧ ∃ g V, atEnd H.outside own.leaves s g s.regs.SP_EL0 none V t ∧ H.Keeps s g ∧ AllPoint s H.lists m.lists g H.nodes nodes ∧ H.answer.Holds s g r.result (lengths H.arrays m.arrays) ∧
      (∀ w ∈ H.results, w.ok g) ∧ H.vectors.Control t ∧ FloatResult.Holds t _ r.float ∧ Others H.outside H.library own s all V ∧ r.left.Holds base own.errno s V m
  | .leaves i said left => ∃ g d fl V, atEnd H.outside own.leaves s g (below s d) fl V t ∧ d ≤ n ∧ d % 16 = 0 ∧
      H.exits[i].said.Holds s g said (lengths H.arrays m.arrays) ∧ Others H.outside H.library own s all V ∧ left.Holds base own.errno s V m
  | .asks .. => False

/-- THE JOINT CLAIM for the load address `base` (fixed addresses: 0). From every call that meets the premises, and whatever the called functions answer within their descriptions, the function comes to an end
that the model allows (`value` is a relation; `exactly f` for a function that computes one answer): it returns, or it leaves at an exit. There the result, the described memory and the variables hold what the model says, the listed calls were those that the model names, and every
other byte is as before, but for the lent stack and, if a function of the C library is called, the library's own memory. For every place and value of the guard, and for every such memory of the library. -/
def WorksJoint (models : Models H.assumed) (base : BitVec 64) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (steps : Option (H.Seen → H.Held → Nat))
    (value : H.Seen → H.Held → End H → Prop) : Prop :=
  ExitsOutside H base ∧
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called (H.code base) (H.reaches base) plan E s <| ∀ (own : Own) (h : Hidden H.guard) (m : H.Held),
    H.Premises models base allowed stack E s own h m →
    let n := stack (H.seen s) m
    let ours := H.allAreas base s h n m
    let all := ours ++ H.errnoArea own
    Ends H.vectors.any (H.assumed.map (Assumption.far base own s)) (!H.exits.isEmpty) (steps.map fun k => k (H.seen s) m) plan (fun _ => E) s (H.scope all)
      fun full h t => (full = true → H.Follows base own E value s m h) ∧ ∃ e, value (H.seen s (H.replies own h)) m e ∧ (full = true → H.Arrives base E s t e) ∧ H.Holds base s own m n all t e

/-! ## 9. The certificate -/
/-- `fixed`: for programs whose addresses the linker has fixed. `anywhere`: for every load address. -/
inductive Load | fixed | anywhere
def Load.All : Load → (BitVec 64 → Prop) → Prop | .fixed, P => P 0 | .anywhere, P => Claim.Anywhere P

/-- Sizes of what moves with the load address: codes, tables, places of the loader, the slot, variables, the first instruction of each function assumed by name. -/
def Header.moving (base : BitVec 64) : List Nat := (H.code base :: H.reaches base).map (4 * ·.text.count) ++ (H.tables base).map (·.bytes.length) ++ H.guard.toList.map (fun _ => 8) ++ H.vars.map (·.size) ++
  (H.assumed.filter fun a => !a.entry.pointer).map fun _ => 4
/-- Sizes of what stays: stack, structs, arrays, return address, guard, errno, the first instruction of each function behind a pointer. -/
def Header.staying (s : State) (n : Nat) (m : H.Held) : List Nat := n :: (H.argumentAreas s m ++ H.structAreas s m ++ listAreas s H.lists m.lists).map (·.size) ++ [4] ++ H.guard.toList.map (fun _ => 8) ++ (if H.library || H.errno then [4] else []) ++
  (H.assumed.filter fun a => a.entry.pointer).map fun _ => 4
/-- As `SmallGuarded`: the example, moved, is an example for all but a few thousand load addresses, for each pair of a thing that moves and one that stays rules out only the places where the two meet. That argument is not proved in Lean. -/
def Header.Small (base : BitVec 64) (s : State) (n : Nat) (m : H.Held) : Prop :=
  (H.moving base).length ≤ 17 ∧ (H.moving base).length * (H.staying s n m).sum + (H.staying s n m).length * (H.moving base).sum ≤ most
def Load.anywhere? : Load → Bool | .fixed => false | .anywhere => true

/-- ONE call in which ALL premises hold together. `ends`: an end that the model allows for it; with listed calls: after some answers, and nobody shows that these answers can come. `used`: number of an assumption behind a pointer whose function it really calls. `full`: every struct is there and no array is
empty. The guard shares no byte with the slot, a table or a code. Two tables may overlap, as a linker makes them. For assumed functions by name it says only that there is room for unknown code at their start (`LeavesRoom`), not that they behave: that is shown for no library. -/
def Example (load : Load) (full : Bool) (used : Option Nat) (ends : Option (Fin H.exits.length)) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (maxStack : Nat)
    (value : H.Seen → H.Held → End H → Prop) : Prop :=
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held),
    let n := stack (H.seen s) m
    let ours := H.allAreas base s h n m
    let all := ours ++ H.errnoArea own
    let args := H.argumentAreas s m
    let fs := H.code base :: H.reaches base
    Placed base ∧ Loaded plan E fs ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc (H.code base).pc (H.code base).text 0) s ∧ E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧
    (∃ replies e, (H.listed = [] → replies = []) ∧ value (H.seen s replies) m e ∧ e.Is ends) ∧ (H.signs = true → CanSign s) ∧ (H.vectors.any = true → Simd.Enabled s) ∧ (∀ e ∈ H.exits, ∃ w, E.code (e.start base) w) ∧
    Each (fun a k => a.entry.pointer = true → a.Holds k H.caller base own E s fs) H.assumed models ∧
    (∀ k, used = some k → Nth (fun a i => ∃ j, ∃ d ∈ a.places j, ∃ v, Comes H.outside own E s a.entry j (base + BitVec.ofNat 64 d) (a.entry.start base s) v ∧
      Owed E s a.entry j (a.entry.start base s) a.room v ∧ (a.contract i H.caller base own).Owes a.room E v) H.assumed models k) ∧
    (∀ a ∈ H.assumed, a.entry.pointer = false → a.entry.start base s ≠ E.ret ∧ ∀ c ∈ all, ∀ i < 4, ¬ bytes c.start c.size (a.entry.start base s + BitVec.ofNat 64 i)) ∧
    H.given base E s own h m ∧ allowed (H.seen s) m ∧ s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧
    ApartAll H.meet all ∧ (load.anywhere? = true → H.Small base s n m) ∧ OutsideCode 0 (guardData base H.guard h) fs ∧
    ApartAll (oneRoot H.blocks H.arrays) (⟨true, below s n, n⟩ :: ((args ++ constantAreas 0 (guardData base H.guard h)).map (fun a => { a with written := true }) ++ constantAreas base (H.tables base) ++
      (variableAreas base H.vars ++ H.errnoArea own).map fun a => { a with written := true }) ++
      (Memory.structAreas s H.structs m.structs).map (fun a => { a with written := true }) ++ Memory.textAreas s H.structs m.structs ++ (listAreas s H.lists m.lists).map fun a => { a with written := true }) ∧
    ((H.library || H.errno || H.enters) = true → own.Lasting H.outside ∧ own.Starts s H.outside) ∧ ((H.library || H.enters) = true → AwayFrom own ours ∧ ∀ i < 4, own.bytes s (own.errno + BitVec.ofNat 64 i)) ∧
    (full = true → (∀ a ∈ args, 0 < a.size) ∧ Ordinary H.blocks H.arrays s m.blocks m.arrays ∧ LongStructs H.structs m.structs ∧ LongLists H.lists m.lists ∧ ∀ a ∈ H.structAreas s m ++ listAreas s H.lists m.lists, 2^32 ≤ a.start.toNat)

/-- What the header says about returning; see WorksOrLeaves. -/
inductive Returning | back | onlyWithout | never  deriving DecidableEq

/-- Where a pointer may stand that nobody else describes: in an argument register of its own, or in a field of 8 bytes of a struct that is read. That struct may be NULL: then the pointer counts as NULL, too. -/
def pointerAt (blocks : List Block) (arrays : List ArrayArg) : Place → Bool
  | .reg r => decide (r < 8) && !((registerRows blocks arrays []).any fun row => row.1 == r)
  | .stored base offset => offset % 8 == 0 && blocks.any fun b => b.place == base && b.use.reads && b.parts.any fun p => p.offset == offset && p.size == 8 && p.count == 1
  | _ => false
def codedSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (cs : List CodedArg) : Bool :=
  cs.all (fun c => pointerAt blocks arrays c.place && inputs.all fun w => c.place.direct != some w.reg) && ((cs.map (·.place)).eraseDups.length == cs.length)
/-- At most eight arguments, each of 32 or 64 bits, and such a result. -/
def widths (ws : List Nat) (r : Option Nat) : Bool := decide (ws.length ≤ 8) && ws.all (fun w => w == 32 || w == 64) && r.all (fun w => w == 32 || w == 64)

/-- Results that a description of a called function may have: nothing, the low bits of a register, 128 bits in two registers, or two such results. Not a position in an array, and no result with a tag: they would need proofs of their own. -/
def tellable : Answer → Bool | .void => true | .bits _ low w => low == 0 && decide (w ≤ 64) | .wide _ _ => true | .both a b => tellable a && tellable b | _ => false
def answerRegisters : Answer → List Nat | .bits r _ _ => [r] | .wide lo hi => [lo, hi] | .both a b => answerRegisters a ++ answerRegisters b | _ => []
/-- Registers that hold the result: a description that also `keeps` one of them would contradict itself. -/
def Says.results : Says → List Nat | .library .. => [0] | .described d => answerRegisters d.answer

/-- What the kernel computes about the header. -/
def Assumption.sound (H : Header) (a : Assumption) : Bool :=
  (match a.entry with | .at_ d => decide (0 < d) && decide (d < 2^54) && d % 4 == 0 | .behind p => pointerAt H.blocks H.arrays p) &&
  !a.everywhere.isEmpty && a.keeps.all (fun r => decide (r < 19) && !a.says.results.contains r) && a.everywhere.all (fun d => decide (d < 2^54) && d % 4 == 0) &&
  match a.says with
  | .library _ => a.entry.pointer == false && a.room % 16 == 0
  | .described d => (!d.errno || (d.library && H.errno)) && Works.headerSound d.blocks d.arrays d.inputs [] 18 d.answer [] a.room && d.blocks.all (fun b => b.use != .scratch) &&
      d.arrays.all (fun b => decide (0 < b.size) && b.use != .scratch && b.length != .given && (b.use.reads || b.length.settled)) && (tellable d.answer && (answerRegisters d.answer).all fun r => decide (r ≤ 17)) && widths d.floats d.float &&
      nullableSound d.arrays d.nullable && codedSound d.blocks d.arrays d.inputs d.coded && (!d.usesFloat || match H.vectors with | .float .. => true | _ => false) &&
      variablesSound [] d.vars && d.vars.all fun v => H.vars.any fun w => w.at_ == v.at_ && w.size == v.size && (!v.written || w.written)
/-- No assumed function named by its place begins inside a table, a variable, a place of the loader or the slot. -/
def Header.startsClear : Bool := H.assumed.all fun (a : Assumption) => match a.entry with
  | .behind _ => true
  | .at_ d => H.vars.all (fun v => v.apart d 4) && (H.links.all fun l => decide (l.1 + 8 ≤ d) || decide (d + 4 ≤ l.1)) &&
      (H.guard.toList.all fun g => decide (g + 8 ≤ d) || decide (d + 4 ≤ g)) && H.data.all fun c => decide (d + 4 ≤ c.at_) || decide (c.at_ + c.bytes.length ≤ d)
/-- Pointers that the header names outside of `blocks`, `arrays`, `structs` and `lists`. -/
def Header.pointers : List Place := H.coded.map (·.place) ++ H.points.map (·.1) ++ H.assumed.filterMap fun a => match a.entry with | .behind p => some p | .at_ _ => none
/-- As `Memory.byArguments`, for one array of structs. -/
def structsByArguments (blocks : List Block) (t : StructArray) : Bool :=
  t.first.place.byArguments blocks && match t.count with | .is l => l.byArguments blocks | .endsAt p => p.byArguments blocks | .until .. => true
def Header.sound (maxStack : Nat) : Bool :=
  Works.headerSound H.blocks H.arrays H.inputs H.meet H.kept H.answer H.results maxStack && constantsSound H.data && variablesSound (H.links.map (fun l => ⟨l.1, bytes8 0⟩) ++ H.data) H.vars &&
  pairwise (fun a b => decide (a.1 + 8 ≤ b.1) || decide (b.1 + 8 ≤ a.1)) H.links && H.links.all (fun l => decide (0 < l.1) && l.1 % 8 == 0 && decide (l.1 + 8 ≤ 2^54) && decide (l.2 < 2^54) &&
    H.data.all fun c => decide (c.at_ + c.bytes.length ≤ l.1) || decide (l.1 + 8 ≤ c.at_)) &&
  (match H.guard with | none => true | some slot => guardedSound slot H.data && H.vars.all (fun v => v.apart slot 8) && H.links.all fun l => decide (l.1 + 8 ≤ slot) || decide (slot + 8 ≤ l.1)) &&
  nullableSound H.arrays H.nullable && codedSound H.blocks H.arrays H.inputs H.coded && H.points.all (fun p => pointerAt H.blocks H.arrays p.1 && decide (0 < p.2) && decide (p.2 < 2^54)) && ((H.points.map (·.1)).eraseDups.length == H.points.length) &&
  H.assumed.all (Assumption.sound H) &&
  H.startsClear && ((H.assumed.map (·.entry)).eraseDups.length == H.assumed.length) &&
  ((H.assumed.flatMap fun a => a.everywhere).eraseDups.length == (H.assumed.flatMap fun a => a.everywhere).length) &&
  H.exits.all (fun e => decide (0 < e.distance) && decide (e.distance < 2^54) && e.distance % 4 == 0 && tellable e.said && e.said.sound []) && ((H.exits.map (·.distance)).eraseDups.length == H.exits.length) &&
  structsSound H.blocks H.arrays H.inputs (H.pointers ++ H.lists.map (·.chain.start)) H.structs && listsSound H.blocks H.arrays H.inputs H.pointers H.lists &&
  (H.nodes.isEmpty || (tellable H.answer && H.nodes.all (fun n => decide (n.1 < 8) && decide (n.2 < H.lists.length) && !(answerRegisters H.answer).contains n.1) && pairwise (fun a b => a.1 != b.1) H.nodes)) && widths H.vectors.args H.vectors.result && H.listed.all fun k => decide (k < H.assumed.length)

def argOf (a : Args) (r : Nat) : BitVec 64 := if h : r < 8 then a ⟨r, h⟩ else 0
/-- The arguments that a description READS are the same: addresses with 64 bits, a count of `w` bits and the numbers in `inputs` only with the bits that count. -/
def Described.SameArguments (d : Described) (a b : Args) : Prop :=
  (∀ w ∈ d.inputs, (argOf a w.reg).extractLsb' w.low w.bits = (argOf b w.reg).extractLsb' w.low w.bits) ∧
  (∀ x ∈ d.arrays, match x.length with | .computed (.reg r w _) _ _ _ => (argOf a r).extractLsb' 0 w = (argOf b r).extractLsb' 0 w | _ => True) ∧
  (∀ x ∈ d.coded, ∀ r, x.place.direct = some r → argOf a r = argOf b r) ∧
    ∀ r ∈ (registerRows d.blocks (d.arrays.map fun x => { x with length := match x.length with | .computed (.reg ..) .. => .fixed 0 | l => l }) []).map (·.1), argOf a r = argOf b r
/-- What the author proves about the model of an assumed function: for every allowed call there is an answer, and in each one NULL stays NULL, permitted values stay permitted, and a list keeps its length; the model looks only at arguments
that the description reads and at contents that the function reads. -/
def Says.Fair (o : Outside) : (w : Says) → w.Model → Prop
  | .library .., _ => True
  | .described d, value => (∀ c ∈ d.coded, c.Settled) ∧ (∀ c m, d.allowed c m → (∃ out, value c m out) ∧ ∀ out, value c m out →
      o.Allows out.fresh ∧ KeepsNull d.blocks m.blocks out.left.blocks ∧ KeepsValid d.blocks m.blocks out.left.blocks ∧ KeepsLength d.arrays m.arrays out.left.arrays) ∧
      ∀ c c' m m', d.SameArguments c.x c'.x → c.v = c'.v → SameBlocks d.blocks m.blocks m'.blocks → SameArrays d.arrays m.arrays m'.arrays → m.vars = m'.vars → m.errno = m'.errno → m.coded = m'.coded →
        value c m = value c' m' ∧ d.allowed c m = d.allowed c' m'
/-- What a description asks can be met: some call supplies it. -/
def Says.Possible (room : Nat) (o : Outside) (library : Bool) : (w : Says) → w.Model → Prop | .library .., _ => True | .described d, m => ∃ base own E v, Placed base ∧ (d.contract m o library base own).Owes room E v
/-- TO BE PROVED ONCE, FOR ALL, before any function passes with a DESCRIBED one. Nothing uses it yet. As written it is meant for headers in which every assumed function is `quiet`; for `system` it would have to ask `own.Lasting H.outside`. It says: a described function that passes the header check and is `Fair` does not contradict itself. Whatever supplies what it asks, some state meets everything that it
promises. That contains: the same call fixes the lengths and contents of every form that a description may use. -/
def NeverContradicts : Prop := ∀ (H : Header) (a : Assumption) (value : a.says.Model) (base : BitVec 64) (own : Own) (E : Env) (s v : State) (how : How), a ∈ H.assumed → own.Lasting a.outside → Assumption.sound H a = true → a.says.described? = true →
  a.says.Fair a.outside value → Placed base → E.Safe → Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract value H.caller base own).Owes a.room E v →
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Kept a.outside H.signs how (a.contract value H.caller base own) E a.room v t own

/-- Each place of a call or a jump lies in a code that Lean knows, and behind a call there is an instruction. -/
def PlacesInside (base : BitVec 64) : Prop := ∀ a ∈ H.assumed, ∀ d ∈ a.everywhere,
  ∃ f ∈ H.code base :: H.reaches base, ∃ i, (if d ∈ a.calls then i + 1 else i) < f.text.count ∧ base + BitVec.ofNat 64 d = Layout.pc f.pc f.text i
/-- No assumed function named by its place begins in a code that Lean knows. -/
def AssumedOutside (base : BitVec 64) : Prop := ∀ a ∈ H.assumed, ∀ d, a.entry = .at_ d → Through.Apart (base + BitVec.ofNat 64 d) (H.code base :: H.reaches base)
/-- Tables, variables and the slot share no byte with the code. -/
def MemoryOutside (base : BitVec 64) : Prop :=
  OutsideCode base (H.tables base ++ (H.guard.toList.map fun slot => ⟨slot, bytes8 0⟩)) (H.code base :: H.reaches base) ∧ VariablesOutside base H.vars (H.code base :: H.reaches base)

/-- Everything that must be proved about one function. `Choice`: the claim holds for each choice of the models of the assumed functions, "whatever the comparison computes"; for one fixed model take `Unit`. -/
structure CertifiedJoint {Choice : Type} (load : Load) (returning : Returning) (models : Choice → Models H.assumed) (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (maxStack : Nat) (steps : Option (H.Seen → H.Held → Nat)) (value : Choice → H.Seen → H.Held → End H → Prop) : Prop where
  sound : H.sound maxStack = true
  /-- The number of the bytes in `coded` is fixed by the bytes. -/
  settled : ∀ c ∈ H.coded, c.Settled
  fair : ∀ c, Each (fun a m => a.says.Fair a.outside m ∧ a.says.Possible a.room a.outside H.library m) H.assumed (models c)
  outside : load.All fun base => MemoryOutside H base ∧ AssumedOutside H base ∧ PlacesInside H base
  aligned : load.All fun base => (alignedFor H.arrays (H.code base) && (H.reaches base).all Code.aligned) = true
  /-- The conditions name only x0 to x7: needed where the example is moved. -/
  byArguments : (!load.anywhere? || (Memory.byArguments H.blocks H.arrays H.inputs && H.structs.all (structsByArguments H.blocks) && H.lists.all fun l => l.chain.start.byArguments H.blocks)) = true
  dataAligned : ((H.data.isEmpty && H.links.isEmpty && H.vars.isEmpty && H.structs.isEmpty && H.lists.isEmpty && H.guard.isNone) || !H.arrays.any ArrayArg.anyAddress) = true
  bounded : ∀ (base : BitVec 64) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held), H.given base E s own h m → allowed (H.seen s) m → stack (H.seen s) m ≤ maxStack ∧ stack (H.seen s) m % 16 = 0
  told : H.answer.untold = anyOf
  shiftsTold : shifted (H.structs.map (·.first) ++ H.lists.map (·.node) ++ H.blocks) H.arrays = shifts
  /-- `back`: some call with everything there returns. `never`: no allowed call returns. `onlyWithout`: some call returns, but none with everything there. -/
  returns : match returning with
    | .back => ∃ c, Example H load true none none (models c) allowed stack maxStack (value c)
    | .onlyWithout => (∃ c, Example H load false none none (models c) allowed stack maxStack (value c)) ∧ (∃ c i, Example H load true none (some i) (models c) allowed stack maxStack (value c)) ∧
        ¬ ∃ c, Example H load true none none (models c) allowed stack maxStack (value c)
    | .never => (∀ c x m e, allowed { x with replies := [] } m → value c x m e → ¬ e.Is none) ∧ ∃ c i, Example H load true none (some i) (models c) allowed stack maxStack (value c)
  leaves : ∀ i, ∃ c, Example H load false none (some i) (models c) allowed stack maxStack (value c)
  pointers : ∀ k a, H.assumed[k]? = some a → a.entry.pointer = true → ∃ c e, Example H load false (some k) e (models c) allowed stack maxStack (value c)
  works : ∀ c, load.All fun base => WorksJoint H (models c) base allowed stack steps (value c)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
