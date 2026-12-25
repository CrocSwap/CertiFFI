/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Access
public import CertiFFI.Card.Entry.CallSafety.Claim

/-! The claim about a function that reads structs through pointers. See Claim.lean for `Called`, `Returns` and `Kept`.
Acceptance builds the list of blocks from the `certify` line. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A field: `count` elements of `size` bytes, one after another, from `offset` bytes behind the start of the struct. -/
structure Part where
  offset : Nat
  size : Nat
  count : Nat

/-- What the fields hold, in order. A plain field is a vector with one element. -/
def Contents : List Part → Type
  | [] => Unit
  | p :: ps => Vector (BitVec (p.size * 8)) p.count × Contents ps

/-- The struct at `base` holds `x`. -/
def Holds (V : Bytes) (base : BitVec 64) : (ps : List Part) → Contents ps → Prop
  | [], _ => True
  | p :: ps, x => (∀ i (hi : i < p.count), Versions.wordView V
      (base + BitVec.ofNat 64 (p.offset + p.size * i)) p.size x.1[i]) ∧ Holds V base ps x.2

/-- A struct of `size` bytes that x`reg` points to. With `null`, x`reg` may also be 0, and then there is no struct. -/
structure Block where
  reg : Nat
  size : Nat
  align : Nat
  parts : List Part
  null : Bool

/-- The type of the model's argument: the contents, or an `Option` of them if the pointer may be 0. -/
def OrNull (null : Bool) (α : Type) : Type :=
  match null with | true => Option α | false => α

def OrNull.option {α : Type} : (null : Bool) → OrNull null α → Option α
  | true, x => x
  | false, x => some x

/-- What the caller must supply for a struct with contents `x`: all its bytes, also those in no field, in ordinary memory
that can be read, below 2^55, and an aligned address that is not 0. -/
structure BlockGiven (b : Block) (s : State) (x : Contents b.parts) : Prop where
  some : arg 64 s b.reg ≠ 0
  aligned : (arg 64 s b.reg).toNat % b.align = 0
  read : Access.ReadGrant s (arg 64 s b.reg) b.size
  holds : Holds (memory s) (arg 64 s b.reg) b.parts x

/-- The arguments of the model that come from structs, in header order. -/
def Ins : List Block → Type
  | [] => Unit
  | b :: bs => OrNull b.null (Contents b.parts) × Ins bs

/-- Every struct is supplied, or its pointer is 0 and the model gets `none`. -/
def All (s : State) : (bs : List Block) → Ins bs → Prop
  | [], _ => True
  | b :: bs, x => (match OrNull.option b.null x.1 with
      | some y => BlockGiven b s y
      | none => arg 64 s b.reg = 0) ∧ All s bs x.2

/-- `size` bytes from `start` on. `written`: the function may change them. -/
structure Area where
  written : Bool
  start : BitVec 64
  size : Nat

/-- The bytes of the structs. A pointer that is 0 gives no bytes. -/
def areas (s : State) : (bs : List Block) → Ins bs → List Area
  | [], _ => []
  | b :: bs, x => ⟨false, arg 64 s b.reg, if (OrNull.option b.null x.1).isSome then b.size else 0⟩ :: areas s bs x.2

def InAreas (all : List Area) (p : BitVec 64) : Prop := ∃ a ∈ all, bytes a.start a.size p

/-- The function reads the structs and touches no other data. It returns `value` of their contents and of the number
arguments in the lower `bits` bits of x`result`. The stack pointer, the memory and the registers from x`kept` on are as before.
Structs may overlap or be the same. Nothing is said for a pointer that is neither valid nor, where allowed, 0. -/
def ReadsBlocks (bits : Nat) (f : Code) (blocks : List Block) (kept result : Nat)
    (steps : State → Ins blocks → Nat) (value : State → Ins blocks → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <| ∀ xs, All s blocks xs →
    Returns plan E s (InAreas (areas s blocks xs)) (steps s xs) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s xs

/-- One start state meets every premise of `ReadsBlocks`, and every struct is there, also those with `or null`. Acceptance demands a proof,
so that no claim is empty. Its TYPE is built from the certify line by accept.lean, never by the generator, which could shorten the list of
blocks. Read structs may overlap, so nothing says that they lie apart. -/
def ReadsBlocks.Satisfiable (f : Code) (blocks : List Block) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks),
    Loaded plan E [f] ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ All s blocks xs ∧ ∀ a ∈ areas s blocks xs, 0 < a.size

/-! ## What the kernel computes for the header (acceptance demands `true`) -/

/-- Fields in increasing order, without overlap, inside the struct, each at a multiple of its size. -/
def partsSound (size : Nat) : Nat → List Part → Bool
  | _, [] => true
  | low, p :: ps => decide (low ≤ p.offset) && [1, 2, 4, 8].contains p.size && p.offset % p.size == 0 &&
      decide (0 < p.count) && decide (p.offset + p.size * p.count ≤ size) && partsSound size (p.offset + p.size * p.count) ps

def Block.sound (b : Block) : Bool :=
  decide (0 < b.size) && decide (b.size ≤ 65536) && [1, 2, 4, 8, 16].contains b.align && b.size % b.align == 0 &&
    partsSound b.size 0 b.parts

/-- `numbers` are the registers of the number arguments. -/
def headerSound (bits : Nat) (blocks : List Block) (numbers : List Nat) (kept result : Nat) : Bool :=
  let used := blocks.map (·.reg) ++ numbers
  blocks.all Block.sound && !blocks.isEmpty && used.all (· < 8) && used.eraseDups.length == used.length &&
    [8, 16, 32, 64].contains bits && decide (kept ≤ 18) && decide (result ≤ 17) &&
    decide ((blocks.filter (·.null)).length ≤ 3)

end CertiFFI.Card.Entry.CallSafety.Claim
end
