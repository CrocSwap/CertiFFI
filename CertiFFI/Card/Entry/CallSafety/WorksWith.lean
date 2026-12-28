/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.StoreListWords
public import CertiFFI.Card.Entry.CallSafety.LibraryCalls

/-! Definitions only.
The claim about a function that reads constants of the program file (`data`) or calls functions that are only ASSUMED (`assumed`).
With both lists empty it is exactly `Works`, and the certificate exactly `Certified` (proved in WorksWithRules).
The load address `base` stands once, as an argument; constants and assumed functions are given by their distance from it, plain numbers. Fixed addresses: base = 0.
The load address is a page start below 2^54 (`Placed`): a claim for every load address has `Placed base` as its premise.

LEAN KNOWS NEITHER THE PROGRAM FILE NOR THE ASSUMED FUNCTIONS. Acceptance must build both arguments itself:
* `data`: each constant that the header names, and those of the called functions, once. Distance and bytes come from acceptance's own reader of the file, which refuses
  memory that the program, its startup or the loader can write. A constant too many makes the claim weaker, so none may be added.
* `assumed`: from the headers of the assumed functions. The message must name each of them: if one does not do what its header says, the claim says nothing.
  The claim has no other place for an assumption. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A load address: the start of a page, and low enough that every distance used here ends below 2^55. -/
def Placed (base : BitVec 64) : Prop := base.toNat % 4096 = 0 ∧ base.toNat < 2^54

/-! ## Constants of the program file -/
/-- Bytes of the program file, and how far from the load address they stand. -/
structure Constant where (at_ : Nat) (bytes : List (BitVec (1 * 8)))
/-- Where they stand in memory. -/
def Constant.start (base : BitVec 64) (c : Constant) : BitVec 64 := base + BitVec.ofNat 64 c.at_
/-- At the call the bytes of the file stand there and can be read. -/
def FileData (s : State) (base : BitVec 64) (data : List Constant) : Prop := ∀ c ∈ data,
  c.start base ≠ 0 ∧ base.toNat + c.at_ + c.bytes.length ≤ 2^55 ∧ Access.ReadGrant s (c.start base) c.bytes.length ∧
  StoreLoop.Words (memory s) (c.start base) 1 c.bytes
def constantAreas (base : BitVec 64) (data : List Constant) : List Area := data.map fun c => ⟨false, c.start base, c.bytes.length⟩

/-- Not empty, not at distance 0 (there stands the head of the file), and it ends at or below 2^54, so below 2^55 wherever the file is loaded. -/
def Constant.fine (c : Constant) : Bool := decide (c.at_ ≠ 0) && !c.bytes.isEmpty && decide (c.at_ + c.bytes.length ≤ 2^54)
/-- The same byte wherever both have one. A linker puts the text "ab" into the end of "xab", so a caller and its callee can have overlapping constants. -/
def Constant.agree (a b : Constant) : Bool := (a.at_ == b.at_ && a.bytes == b.bytes) ||
  decide (a.at_ + a.bytes.length ≤ b.at_) || decide (b.at_ + b.bytes.length ≤ a.at_) ||
  (List.range a.bytes.length).all fun i =>
    let p := a.at_ + i
    decide (p < b.at_) || decide (b.at_ + b.bytes.length ≤ p) || a.bytes[i]? == b.bytes[p - b.at_]?
/-- The kernel checks the whole joined list, for two good lists can still contradict each other. -/
def constantsSound (data : List Constant) : Bool := data.all Constant.fine && data.all fun a => data.all fun b => a.agree b
/-- (distance from the load address, number of bytes) -/
def constantRanges (data : List Constant) : List (Nat × Nat) := data.map fun c => (c.at_, c.bytes.length)
/-- No constant shares a byte with one of these codes, wherever they stand in memory. -/
def OutsideCode (base : BitVec 64) (data : List Constant) (fs : List Code) : Prop := ∀ c ∈ data, ∀ f ∈ fs,
  (c.start base).toNat + c.bytes.length ≤ (Layout.pc f.pc f.text 0).toNat ∨ (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ (c.start base).toNat

/-! ## What is assumed about a called function -/
/-- What the caller has to supply is what `Works` asks. What the function may change are the written areas. What it gives is what `value` says.
All areas lie apart (no `meet`): two structs that may be the same one could get two different contents. -/
def contractOf (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (answer : Answer)
    (allowed : State → Ins blocks → Rows arrays → Prop)
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Library.Contract where
  Owes room E v := (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ ∃ xs ys, All E v blocks xs ∧ Supply E v arrays ys ∧ allowed v xs ys ∧
    ApartAll [] (⟨true, below v room, room⟩ :: (areas v blocks xs ++ arrayAreas v arrays ys))
  Changes v q := ∃ E xs ys, All E v blocks xs ∧ Supply E v arrays ys ∧ allowed v xs ys ∧
    ∃ a ∈ areas v blocks xs ++ arrayAreas v arrays ys, a.written = true ∧ bytes a.start a.size q
  Gives v t := ∀ E xs ys, All E v blocks xs → Supply E v arrays ys → allowed v xs ys →
    answer.Holds v t.regs.gpr (value v xs ys).1 (lengths arrays ys) ∧ BlocksAfter v (memory t) blocks xs (value v xs ys).2.1 ∧
      ArraysAfter v (memory t) arrays ys (value v xs ys).2.2


/-- What the author proves beside the model, for every input: NULL stays NULL. -/
def KeepsNull : (bs : List Block) → Ins bs → Outs bs → Prop
  | [], _, _ => True
  | b :: bs, x, y => (b.use.writes = true → ((OrNull.option b.null x.1).isSome = (Back.option b.use b.null y.1).isSome)) ∧ KeepsNull bs x.2 y.2
/-- Every permitted value stays permitted. -/
def KeepsValid : (bs : List Block) → Ins bs → Outs bs → Prop
  | [], _, _ => True
  | b :: bs, x, y => (match Back.option b.use b.null y.1 with | some z => Valid b.parts z | none => True) ∧ KeepsValid bs x.2 y.2

/-- The model gives as many elements as there were. -/
def KeepsLength : (more : List ArrayArg) → Rows more → Results more → Prop
  | [], _, _ => True
  | a :: more, x, z => (match Back.option a.use false z.1 with | some w => w.length = x.1.length | none => True) ∧ KeepsLength more x.2 z.2
/-- The length is fixed or a number that the caller passes. Not: a length that is found by reading the array, or none at all. -/
def Length.settled : Length → Bool
  | .fixed _ | .reg _ | .sum _ _ | .stored _ _ _ | .computed _ _ _ _ | .asMany _ _ _ | .anywhere _ => true
  | .endAt _ | .upTo _ _ | .given => false
/-- Contents that the memory fixes: only read or updated. For `fill` and `scratch` the assumption would speak of all contents at once. -/
def Block.tied (b : Block) : Bool := b.use.reads
def ArrayArg.tied (a : ArrayArg) : Bool := decide (0 < a.size) && a.use.reads && a.length.settled
/-- No result, or the low bits of one register that a called function may change. -/
def Answer.simple : Answer → Bool
  | .void => true
  | .bits r low w => decide (r ≤ 17) && low == 0 && decide (w ≤ 64)
  | _ => false

/-- One assumed function: where it stands, the stack it gets, all BLs to it, and its description and model, as for a function that is proved. -/
structure Assumed where
  distance : Nat
  room : Nat
  sites : List Nat
  blocks : List Block
  arrays : List ArrayArg
  inputs : List RegBits
  answer : Answer
  allowed : State → Ins blocks → Rows arrays → Prop
  value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays
def Assumed.start (base : BitVec 64) (a : Assumed) : BitVec 64 := base + BitVec.ofNat 64 a.distance
def Assumed.contract (a : Assumed) : Library.Contract := contractOf a.blocks a.arrays a.inputs a.answer a.allowed a.value
/-- THE ASSUMPTION, in the words that are used for memcpy. -/
def Assumed.Holds (a : Assumed) (base : BitVec 64) (E : Env) (s : State) : Prop :=
  Library.AssumedAt a.contract E a.room s (a.start base) (a.sites.map fun d => base + BitVec.ofNat 64 d)
/-- The header check of a proved function, and the three limits above. The kernel computes it. -/
def Assumed.sound (a : Assumed) : Bool :=
  decide (0 < a.distance) && decide (a.distance < 2^54) && a.distance % 4 == 0 && Works.headerSound a.blocks a.arrays a.inputs [] 18 a.answer [] a.room &&
    a.blocks.all Block.tied && a.arrays.all ArrayArg.tied && a.answer.simple
/-- The arguments that the header names are the same: the bits in `inputs`, and each register that holds a pointer, a count or an end. -/
def Assumed.SameArguments (a : Assumed) (s t : State) : Prop :=
  (∀ w ∈ a.inputs, (Claim.reg 64 s.regs.gpr w.reg).extractLsb' w.low w.bits = (Claim.reg 64 t.regs.gpr w.reg).extractLsb' w.low w.bits) ∧
    ∀ r ∈ (registerRows a.blocks a.arrays []).map (·.1), Claim.reg 64 s.regs.gpr r = Claim.reg 64 t.regs.gpr r
/-- What the author proves about the model, for every input: NULL stays NULL, permitted values stay permitted, a list keeps its length, and the model
looks only at the arguments that the header names and at the contents. For a proved function x0 to x7 are enough, for there Lean checks the answer. Here nobody
does: a model that looks at x7, in a header without x7, would say "the answer is whatever stands in x7". -/
structure Assumed.Fair (a : Assumed) : Prop where
  nulls : ∀ v x y, KeepsNull a.blocks x (a.value v x y).2.1
  valid : ∀ v x y, KeepsValid a.blocks x (a.value v x y).2.1
  lengths : ∀ v x y, KeepsLength a.arrays y (a.value v x y).2.2
  named : ∀ s t : State, a.SameArguments s t → a.value s = a.value t ∧ a.allowed s = a.allowed t
/-- The first instruction of an assumed function shares no byte with a code that Lean knows. -/
def UnknownCode (base : BitVec 64) (assumed : List Assumed) (fs : List Code) : Prop := ∀ a ∈ assumed, ∀ f ∈ fs,
  (a.start base).toNat + 4 ≤ (Layout.pc f.pc f.text 0).toNat ∨ (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ (a.start base).toNat

/-- No assumed function begins inside a constant: its first instruction would be known, and it could contradict the assumption. -/
def Assumed.outside (assumed : List Assumed) (data : List Constant) : Bool := assumed.all fun a => data.all fun c =>
  decide (a.distance + 4 ≤ c.at_) || decide (c.at_ + c.bytes.length ≤ a.distance)
/-- No assumed function begins directly behind a call of one of them. There the return address would be the start of the function, so the call would be over
before the first step, and the assumption could not hold. -/
def Assumed.sitesSound (assumed : List Assumed) : Bool := assumed.all fun a => a.sites.all fun d => decide (d < 2^54) && assumed.all fun b => d + 4 != b.distance
/-- Each place of a call, and the instruction behind it, to which the function returns, are of one code that Lean knows. That ALL calls are named is not said; a proof can use only the named ones. -/
def SitesInside (base : BitVec 64) (assumed : List Assumed) (fs : List Code) : Prop := ∀ a ∈ assumed, ∀ d ∈ a.sites,
  ∃ f ∈ fs, ∃ i, i + 1 < f.text.count ∧ base + BitVec.ofNat 64 d = Layout.pc f.pc f.text i

/-! ## The claim -/
/-- `Works` with two premises more: the assumption about each function in `assumed`, and that `data` stand in memory. The function may read `data`; each
written area lies apart from them. They come last in the list of areas, so no position in `meet` moves. With an assumed function the end is that of
`EndedLibrary`, which promises less than `Ended`. Everything else is as in `Works`. -/
def WorksWith (assumed : List Assumed) (base : BitVec 64) (data : List Constant) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ a ∈ assumed, a.Holds base E s) → FileData s base data →
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys ++ constantAreas base data)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    EndedLibrary (assumed.map (·.start base)) (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-! ## The certificate -/
/-- At the start of each assumed function there is room for code that nobody knows: its first instruction shares no byte with `all`, and the caller does not return
there. If every allowed call had known bytes at that place, the assumption could fail in every one of them, and the claim would say nothing. -/
def LeavesRoom (assumed : List Assumed) (base : BitVec 64) (E : Env) (all : List Area) : Prop := ∀ a ∈ assumed, a.start base ≠ E.ret ∧
  ∀ c ∈ all, ∀ i < 4, ¬ bytes c.start c.size (a.start base + BitVec.ofNat 64 i)
/-- `Satisfiable`, and in the SAME call the constants stand in memory and there is room for the assumed functions. The constants stay read-only in the last `ApartAll`,
for two of them may overlap; `Assumed.outside` keeps them away from the assumed starts. It does NOT say that the assumed functions behave as assumed: see `Assumed.Fair`. -/
def SatisfiableWith (assumed : List Assumed) (base : BitVec 64) (data : List Constant) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays),
    let n := stack s xs ys
    let given := areas s blocks xs ++ arrayAreas s arrays ys
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ FileData s base data ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧ allowed s xs ys ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ given, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: (given ++ constantAreas base data)) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: (given.map (fun a => { a with written := true }) ++ constantAreas base data)) ∧
    Ordinary blocks arrays s xs ys ∧ LeavesRoom assumed base E (⟨true, below s n, n⟩ :: given)

/-- `Certified` for `WorksWith`. The fields without a comment are those of `Certified`. It is another type: nothing that asks for `Certified` accepts it.
It says nothing about a call at which one of the bytes of `data` is not mapped yet, and nothing about interrupted runs. -/
structure CertifiedWith (assumed : List Assumed) (base : BitVec 64) (data : List Constant) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  placed : Placed base
  constantsSound : Memory.constantsSound data = true
  assumedSound : assumed.all Assumed.sound = true
  assumedFair : ∀ a ∈ assumed, a.Fair
  /-- One entry for each function: two models for one address could contradict each other. -/
  assumedOnce : (assumed.map (·.distance)).Nodup
  assumedUnknown : UnknownCode base assumed (f :: reaches)
  assumedOutside : Assumed.outside assumed data = true
  assumedReturns : Assumed.sitesSound assumed = true
  assumedSites : SitesInside base assumed (f :: reaches)
  /-- No constant shares a byte with the function or with one that it reaches. -/
  outsideCode : OutsideCode base data (f :: reaches)
  aligned : (alignedFor arrays f && reaches.all Code.aligned) = true
  /-- Beside an array at any address, unaligned 8-byte loads are not stated (`alignedFor`). That is right only if nothing else is read. -/
  dataAligned : (data.isEmpty || !arrays.any ArrayArg.anyAddress) = true
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → allowed s xs ys → stack s xs ys ≤ maxStack ∧ stack s xs ys % 16 = 0
  named : ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) → value s = value t ∧ allowed s = allowed t ∧ stack s = stack t ∧
    steps.map (fun k => k s) = steps.map (fun k => k t)
  told : answer.untold = anyOf
  shiftsTold : shifted blocks arrays = shifts
  satisfiable : SatisfiableWith assumed base data f reaches blocks arrays inputs meet allowed stack maxStack
  works : WorksWith assumed base data f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
