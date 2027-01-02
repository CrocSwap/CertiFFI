/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Walk.Pac.Function

/-! Claims about a function of a program or library that Linux may load at any address. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
set_option autoImplicit false

/-- `P` holds wherever Linux loads the file. `base` is the distance by which the whole file is moved, a multiple of
4096: the address in memory is the address in the file plus `base`. -/
def Claim.Anywhere (P : BitVec 64 → Prop) : Prop :=
  ∀ base : BitVec 64, base.toNat % 4096 = 0 → base.toNat < 2^54 → P base

namespace Claim.Memory

/-! Every register that a condition of the caller names is x0 to x7. So no condition is about the link register.
And every pointer and every number that a condition reads from memory lies in a declared block that is read, or in the array itself. -/
def Place.byArguments (blocks : List Block) : Place → Bool
  | .reg r => r ≤ 7
  | .belowSP _ | .start _ | .thread _ => true
  | .before p _ | .after p _ => p.byArguments blocks
  | .stored p o => p.byArguments blocks && pointerIn blocks true p o
  | .plus p q o z => p.byArguments blocks && q.byArguments blocks && numberIn blocks q o z
def Amount.byArguments (blocks : List Block) : Amount → Bool
  | .reg r _ _ => r ≤ 7
  | .stored p o z _ => p.byArguments blocks && numberIn blocks p o z
/-- An array whose first element says how long it is, as `lengthSound` allows it: with `over ≤ plus` it has at least one element, whatever the number is.
So the number lies in the array. -/
def ArrayArg.ownLength (a : ArrayArg) : Bool :=
  match a.length with
  | .computed (.stored p o z signed) plus over times =>
    p == a.place && o == 0 && z == a.size && a.use.reads && !signed && decide (0 < over) && decide (over ≤ plus) && decide (0 < times)
  | _ => false
def Length.byArguments (blocks : List Block) : Length → Bool
  | .fixed _ | .anywhere _ | .upTo _ none | .given => true
  | .reg r | .endAt r | .upTo _ (some (.reg r)) => r ≤ 7
  | .sum _ terms => terms.all fun t => t.2 ≤ 7
  | .stored p o z => p.byArguments blocks && numberIn blocks p o z
  | .computed a _ _ _ => a.byArguments blocks
  | .upTo _ (some (.minus a b)) | .asMany a b _ => a ≤ 7 && b ≤ 7

/-- What the conditions of `Works` may name behind `Anywhere`: the registers x0 to x7, in at most 64 blocks and arrays. The number
matters because each area, however small, rules out at least the load addresses at which the code meets it. Every part lies inside its block, and what
the conditions read from memory lies in the areas. So nothing outside them counts. `check` lets the kernel compute it. -/
def byArguments (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) : Bool :=
  decide (blocks.length + arrays.length ≤ 64) && inputs.all (fun w => w.reg ≤ 7) &&
  blocks.all (fun b => b.place.byArguments blocks && partsSound b.size 0 b.parts) &&
  arrays.all (fun a => a.place.byArguments blocks && (a.length.byArguments blocks || a.ownLength))

/-- The most bytes in the example that `check` asks for: 8 MiB, the usual limit of Linux for the stack.

Why the example must be small: a claim may demand, through a length in a register, an array that covers every address where Linux puts a program.
Its conditions then contradict each other for all these load addresses, and an example for one other address would not show it.
Why a small one is enough: in the forms that `check` accepts, only the place of the code depends on the load address. So the same call, with the code
moved and with the right to write cut to its own areas, meets the conditions for every other load address at which Linux puts programs and the code meets
none of its areas and not its return address. `byArguments` sees to it that each pointer, length and amount that the conditions read from memory
lies in one of these areas, and each part inside its block. At most 64 blocks and arrays with 8 MiB together rule out only a few thousand places.
`Anywhere` speaks of 2^42 places, and Linux chooses from 2^18 to 2^33 of them, depending on its setting. This argument is not proved in Lean. -/
def most : Nat := 2^23

open IsaWitness.Std in
/-- What `check` puts in the place of `allowed` when it asks for the example: the same, and the stack and all areas together have at most `most` bytes. -/
def Small (blocks : List Block) (arrays : List ArrayArg) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) : State → Ins blocks → Rows arrays → Prop :=
  fun s xs ys => allowed s xs ys ∧ stack s xs ys + ((areas s blocks xs ++ arrayAreas s arrays ys).map (·.size)).sum ≤ most

end Claim.Memory

/-! ## Functions that sign their return address

Ubuntu and other systems build nearly every function with `paciasp` at its start and `autiasp` before its return. The two claims here
are `Claim.Frame` and `Claim.Memory.Works` with two more conditions. -/
section
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle

/-- The two conditions: the chip and the system are as `Pac.Signing` says, and the return address is an ordinary one, without bits above
the address space of the program. That the function's own instructions leave the key alone is no condition: Lean proves it for each. -/
def Claim.CanSign (s : State) : Prop :=
  Pac.Signing (seeReset s).regs ∧ ∀ i, Pac.topBit s ≤ i → (s.regs.gpr[30]).getLsbD i = false

namespace Claim
/-- Like `Frame`, for a function that signs its return address. -/
def FrameSigned (bits : Nat) (f : Claim.Code) (kept result frame : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <| Claim.CanSign s →
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Claim.Returns plan E s (IsaWitness.Release.Export.KitMem.InFootX bottom frame) (steps s) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Claim.Kept kept s g ∧
        Versions.Effect (Claim.memory s) V bottom frame ∧ Claim.reg bits g result = value s
end Claim

namespace Claim.Memory
/-- Like `Works`, for a function that signs its return address. -/
def WorksSigned (f : Claim.Code) (reaches : List Claim.Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f reaches plan E s <| Claim.CanSign s →
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    Ended (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2
end Claim.Memory
end

namespace Layout

/-- What the file alone must meet: whole instructions, at an address in the file that leaves room for every base. -/
def movable (address : Nat) (t : Listing.Text) : Bool :=
  decide (0 < t.count ∧ t.entry = 0 ∧ address % 4 = 0 ∧ address + 4 * t.count ≤ 2^54)

theorem fits_moved {base : BitVec 64} {address : Nat} {t : Listing.Text} (ok : movable address t = true)
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    fits (fun _ => base + BitVec.ofNat 64 address) [t] = true := by
  obtain ⟨some, entry, whole, room⟩ := of_decide_eq_true ok
  have start : startVA (fun _ => base + BitVec.ofNat 64 address) t = base.toNat + address := by
    have zero : t.entry.toNat = 0 := by rw [entry]; rfl
    simp only [startVA, BitVec.toNat_add, BitVec.toNat_ofNat, zero]
    omega
  simp only [fits, live, start, List.all_nil, Bool.and_true, decide_eq_true_eq]
  omega

/-- `placed` for one function of a file that is moved by `base`. -/
theorem placed_moved {E : Region.Env} {base : BitVec 64} {address : Nat} {t : Listing.Text} {width : Nat → Nat}
    (ok : movable address t = true) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (code : ∀ i < t.count, E.code (pc (base + BitVec.ofNat 64 address) t i) (t.words i))
    (rows : rowsOK t width = true) :
    Placed (plan (fun _ => base + BitVec.ofNat 64 address) (fun _ => width) [t]) E (base + BitVec.ofNat 64 address) t width :=
  placed (base := fun _ => base + BitVec.ofNat 64 address) (width := fun _ => width) (ts := [t])
    (fits_moved ok page low) (by simp) code rows

end Layout
end CertiFFI.Card.Entry.CallSafety
end
