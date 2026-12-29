/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWith

/-! Definitions only.
The claim about a function that calls through a pointer (`BLR`): the address of the called function stands in an argument register, or in a field of a struct, at the call.

LEAN DOES NOT KNOW WHAT STANDS BEHIND THE POINTER. So each such claim is CONDITIONAL: a person describes the called function (`Target`), and the premise `Target.Holds`
says that the function which really stands there does what the description and the model say. If it doesn't, the claim says nothing about that call, and Lean can't notice.
The premise can be PROVED if the pointer leads to a function of the same program that has a proof, on a page that is not guarded against wrong jumps.

It says nothing about interrupted runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Through
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.Walk (Ready)
set_option autoImplicit false

/-! ## The step through the pointer -/
/-- The machine directly behind a `BLR` to `pc`. It is `At`, but for one thing: the processor still remembers that it came by a call through a register (`BTYPE = 2`). On a
guarded page the first instruction must be one that permits this (`bti c`, `paciasp`); on another page every instruction may stand there. This sentence holds on both. -/
def Landed (E : Env) (pc : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc ∧ s.regs.PSTATE.BTYPE = 2#2 ∧ ∃ w, E.code pc w ∧ Ready s pc w ∧ Small s ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) ∧ ∀ p v, E.code p v → FetchAt s p v

/-- `E`, without the rule that each step ends with `BTYPE = 0`. Only for the one step of the `BLR`. -/
def anyBranch (E : Env) : Env := { E with clears := False }

/-- One step leads from `u` to `v`: to `target`, and x30 is the address behind the call. -/
structure Calls (E : Env) (target : BitVec 64) (u v : State) : Prop where
  step : Run (anyBranch E) 1 u v
  there : Landed E target v
  link : v.regs.gpr[30] = u.regs._PC + 4#64

/-- The function that was started in `s` really comes to its call at `pc`, without having returned before, and the call leads to `target`, in the state `v`. The page tables are
still those of the start: that is true of each such call, and it weakens the assumption. -/
def Enters (E : Env) (s : State) (pc target : BitVec 64) (v : State) : Prop :=
  ∃ k u, Library.Way (Library.Home E s) k s u ∧ At E pc u ∧ Calls E target u v ∧ Walks (seeReset s) (seeReset v)

/-- What every caller owes: `Library.Supplied`, with `Landed` in place of `At`. -/
structure Supplied (E : Env) (target : BitVec 64) (room : Nat) (v : State) : Prop where
  ready : Landed E target v
  back : ∃ w, E.code v.regs.gpr[30] w
  stack : ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 room) room
  aligned : v.regs.SP_EL0.toNat % 16 = 0

/-! ## What is assumed about the function behind one pointer -/
/-- The description. `pointer`: where its address stands at the call of OUR function, `.reg r` or `.stored struct offset`. `room`: the bytes of stack that it may use.
`sites`: the calls through this pointer, by their distance from the load address. The rest describes its arguments and its result, as for a function that is proved. -/
structure Target where
  pointer : Place
  room : Nat
  sites : List Nat
  blocks : List Block
  arrays : List ArrayArg
  inputs : List RegBits
  answer : Answer
  allowed : State → Ins blocks → Rows arrays → Prop
/-- What it computes. The description stands apart from it, so one claim can speak of many functions that differ only in what they compute. -/
abbrev Target.Model (b : Target) : Type := State → Ins b.blocks → Rows b.arrays → b.answer.Value × Outs b.blocks × Results b.arrays
def Target.contract (b : Target) (m : b.Model) : Library.Contract := contractOf b.blocks b.arrays b.inputs b.answer b.allowed m

/-- The first instruction at `target` shares no byte with a code that Lean knows. So `target` is not the place behind a call either: there the call would be over before its first step. -/
def Apart (target : BitVec 64) (fs : List Code) : Prop := ∀ f ∈ fs,
  target.toNat + 4 ≤ (Layout.pc f.pc f.text 0).toNat ∨ (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ target.toNat

/-- THE ASSUMPTION, for the call of our function that begins in `s`. It speaks of ONE address, the one that the pointer holds in this call. If it is NULL, nothing is assumed: a function that does
not test for NULL must exclude it in `allowed`. Otherwise there stands code, it is not ours, and each call that our function really makes there, and for which it has supplied what the description asks, goes as the description and the model say (`Library.Behaves`, the words that
are used for memcpy). On a guarded page this includes that the code begins with an instruction that permits the call. If two pointers hold the same address in a call, both descriptions must
be true of that function; otherwise the claim says nothing about that call. -/
def Target.Holds (b : Target) (m : b.Model) (base : BitVec 64) (E : Env) (s : State) (fs : List Code) : Prop :=
  let target := b.pointer.address s
  target ≠ 0#64 → (∃ w, E.code target w) ∧ Apart target fs ∧
  ∀ pc ∈ b.sites.map (fun d => base + BitVec.ofNat 64 d), ∀ v, Enters E s pc target v → Supplied E target b.room v →
    (b.contract m).Owes b.room E v → Library.Behaves (b.contract m) E b.room v

/-- In the call that begins in `s` our function really calls through this pointer, and it has supplied what the description asks. -/
def Target.Used (b : Target) (m : b.Model) (base : BitVec 64) (E : Env) (s : State) : Prop :=
  let target := b.pointer.address s
  target ≠ 0#64 ∧ ∃ pc ∈ b.sites.map (fun d => base + BitVec.ofNat 64 d), ∃ v, Enters E s pc target v ∧ Supplied E target b.room v ∧ (b.contract m).Owes b.room E v

/-- One model for each description. -/
def Models : List Target → Type
  | [] => Unit
  | b :: bs => b.Model × Models bs
def Each (P : (b : Target) → b.Model → Prop) : (bs : List Target) → Models bs → Prop
  | [], _ => True
  | b :: bs, m => P b m.1 ∧ Each P bs m.2
/-- `P` for number `k` of the list. -/
def Nth (P : (b : Target) → b.Model → Prop) : (bs : List Target) → Models bs → Nat → Prop
  | [], _, _ => False
  | b :: _, m, 0 => P b m.1
  | _ :: bs, m, k + 1 => Nth P bs m.2 k

/-- An argument register that is not also part of the address, the length or the end of a struct or an array; or a field of 8 bytes in a struct that our function may read and that is not NULL. -/
def pointerSound (blocks : List Block) (arrays : List ArrayArg) : Place → Bool
  | .reg r => decide (r < 8) && !((registerRows blocks arrays []).any fun row => row.1 == r)
  | .stored base offset => offset % 8 == 0 && blocks.any fun b => b.place == base && b.use.reads && !b.null &&
      b.parts.any fun p => p.offset == offset && p.size == 8 && p.count == 1
  | _ => false
/-- The header check of a proved function, and the limits that hold for an assumed one. The kernel computes it. -/
def Target.sound (blocks : List Block) (arrays : List ArrayArg) (b : Target) : Bool :=
  pointerSound blocks arrays b.pointer && !b.sites.isEmpty && b.sites.all (fun d => decide (d < 2^54) && d % 4 == 0) &&
    Works.headerSound b.blocks b.arrays b.inputs [] 18 b.answer [] b.room && b.blocks.all Block.tied && b.arrays.all ArrayArg.tied && b.answer.simple

/-- The arguments that the description names are the same. -/
def Target.SameArguments (b : Target) (s t : State) : Prop :=
  (∀ w ∈ b.inputs, (Claim.reg 64 s.regs.gpr w.reg).extractLsb' w.low w.bits = (Claim.reg 64 t.regs.gpr w.reg).extractLsb' w.low w.bits) ∧
    ∀ r ∈ (registerRows b.blocks b.arrays []).map (·.1), Claim.reg 64 s.regs.gpr r = Claim.reg 64 t.regs.gpr r
/-- What the author proves about the model, as in `Assumed.Fair`. `named`: it looks ONLY at the arguments that the description names, addresses too, and at the described contents,
never at the address of the called function, other registers or other memory. -/
structure Target.Fair (b : Target) (m : b.Model) : Prop where
  nulls : ∀ v x y, KeepsNull b.blocks x (m v x y).2.1
  valid : ∀ v x y, KeepsValid b.blocks x (m v x y).2.1
  lengths : ∀ v x y, KeepsLength b.arrays y (m v x y).2.2
  named : ∀ s t : State, b.SameArguments s t → m s = m t ∧ b.allowed s = b.allowed t

/-- Each place of a call is a `BLR` of a code that Lean knows, and the instruction behind it, to which the called function returns, too. That ALL such calls are named is not said; a proof can use
only the named ones. -/
def SitesInside (base : BitVec 64) (behind : List Target) (fs : List Code) : Prop := ∀ b ∈ behind, ∀ d ∈ b.sites,
  ∃ f ∈ fs, ∃ i, i + 1 < f.text.count ∧ base + BitVec.ofNat 64 d = Layout.pc f.pc f.text i ∧ ∃ rn, f.text.op i = .blr rn

/-! ## The claim -/
/-- A run in pieces. `own`: a certified run with its record, as in every claim. `far`: one call through a pointer, to its first return behind the call. Of this call only the two ends are
known. The step of the `BLR` itself writes no memory and has no record. -/
inductive Mixed (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (targets : List (BitVec 64)) (top : BitVec 64) : Nat → State → State → Prop
  | nil (s : State) : Mixed plan E scope targets top 0 s s
  | own {n m : Nat} {s t u : State} : Run E n s t → Recorded plan E scope n s t → Mixed plan E scope targets top m t u →
      Mixed plan E scope targets top (n + m) s u
  | far {n m : Nat} {target : BitVec 64} {s v t u : State} : target ∈ targets → Calls E target s v →
      v.regs.SP_EL0.toNat < top.toNat → Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t → Library.Way (Library.Until E v) n v t → Library.LowFloats v t →
      Mixed plan E scope targets top m t u → Mixed plan E scope targets top (1 + n + m) s u

/-- The function returns after a run in pieces. NOT said, as in `EndedLibrary`: how many steps it takes, anything on time, V0 to V7, V16 to V31, the upper halves of V8 to V15, FPCR, FPSR, DIT,
SSBS, the thread pointers, which bytes the called function reads, and interrupted runs. -/
def Ended (targets : List (BitVec 64)) (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ n t, Mixed plan E scope targets s.regs.SP_EL0 n s t ∧ t.regs._PC = E.ret ∧ Library.LowFloats s t ∧ Done t

/-- `Works` with one premise more: the assumption about each function behind a pointer. -/
def WorksBehind (behind : List Target) (models : Models behind) (base : BitVec 64) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| Each (fun b m => b.Holds m base E s (f :: reaches)) behind models →
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    Ended (behind.map fun b => b.pointer.address s) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-! ## The certificate -/
/-- One call in which ALL premises hold together, the assumptions too, and in which our function REALLY CALLS through pointer number `k`. So a real function stands there, and it does what the
model says for this call. Without `Used` any instruction could stand behind a pointer that is not called. This is more than `SatisfiableWith` asks. -/
def Witnessed (k : Nat) (behind : List Target) (models : Models behind) (base : BitVec 64) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays),
    let n := stack s xs ys
    let given := areas s blocks xs ++ arrayAreas s arrays ys
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ Each (fun b m => b.Holds m base E s (f :: reaches)) behind models ∧
    Nth (fun b m => b.Used m base E s) behind models k ∧
    (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧ allowed s xs ys ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ given, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: given) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: given.map (fun a => { a with written := true })) ∧
    Ordinary blocks arrays s xs ys

/-- The certificate. It is another type than `Certified` and `CertifiedWith`: nothing that asks for one of these accepts it. The fields without a comment are those of `Certified`.
`Choice`: the claim is proved for EACH choice `c`, that is for each model `models c` of the called functions, with the answer `value c`. For one fixed model take `Unit`. A comparison function
for a search can so stay open: "whatever the comparison computes, the search gives …". `witnessed` shows, for each pointer, ONE choice and one call in which all premises hold and the pointer is
called; it does not show this for the other choices. The message must print `Choice` and `models`: with `Unit` the claim is about one fixed model. -/
structure CertifiedBehind {Choice : Type} (behind : List Target) (models : Choice → Models behind) (base : BitVec 64) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat)
    (value : Choice → State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  placed : Placed base
  behindSome : behind.isEmpty = false
  behindSound : behind.all (Target.sound blocks arrays) = true
  behindFair : ∀ c, Each Target.Fair behind (models c)
  /-- One entry for each pointer, and no call in two entries: two models for one call could contradict each other. -/
  behindOnce : (behind.map (·.pointer)).Nodup ∧ (behind.flatMap (·.sites)).Nodup
  behindSites : SitesInside base behind (f :: reaches)
  aligned : (alignedFor arrays f && reaches.all Code.aligned) = true
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → allowed s xs ys → stack s xs ys ≤ maxStack ∧ stack s xs ys % 16 = 0
  /-- The model, the conditions and the stack look only at x0 to x7 and at the described contents. -/
  named : ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) → (∀ c, value c s = value c t) ∧ allowed s = allowed t ∧ stack s = stack t
  told : answer.untold = anyOf
  shiftsTold : shifted blocks arrays = shifts
  witnessed : ∀ k < behind.length, ∃ c, Witnessed k behind (models c) base f reaches blocks arrays inputs meet allowed stack maxStack
  works : ∀ c, WorksBehind behind (models c) base f reaches blocks arrays inputs meet free18 kept answer results allowed stack (value c)
end CertiFFI.Card.Entry.CallSafety.Claim.Through
end
