/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
public import CertiFFI.Card.Entry.CallSafety.Arguments
public import CertiFFI.Card.Entry.CallSafety.Guarded
public import CertiFFI.Card.Entry.CallSafety.WorksRules

/-! The claim for a function with the stack guard of a compiler (`-fstack-protector`) in a file that Linux may load at any address, and its certificate.
`Claim.Guarded` is the one for programs with fixed addresses.

At its start such a function copies a secret number, the guard, into its stack. Before it returns, it compares the copy with the guard. If they differ, it
calls `__stack_chk_fail`, which does not come back. The guard belongs to another file, the loader of the C library. The function finds its address in a place
of its own file, here called the slot, into which the loader has written it.

It is no new kind of claim: `WorksWith` with two more areas that are only read, the slot and the guard.

LEAN DOES NOT READ THE PROGRAM FILE. That the file has a relocation for `__stack_chk_guard` at `slot`, acceptance must check. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## The two places -/

/-- The 8 bytes of a number in memory, lowest first. -/
def bytes8 (x : BitVec 64) : List (BitVec (1 * 8)) := (List.range 8).map fun i => x.extractLsb' (8 * i) 8
/-- A table of the file, named by its address in memory and not by its distance from the start of the file. -/
def Constant.placed (base : BitVec 64) (c : Constant) : Constant := ⟨base.toNat + c.at_, c.bytes⟩
/-- What the function reads beside its arguments: the slot in its file, which holds the address of the guard, the guard, which holds `v`, and its tables.
Counted from address 0, because the guard belongs to another file and can lie below or above this one. -/
def guardedData (base : BitVec 64) (slot : Nat) (guard v : BitVec 64) (data : List Constant) : List Constant :=
  ⟨base.toNat + slot, bytes8 guard⟩ :: ⟨guard.toNat, bytes8 v⟩ :: data.map (Constant.placed base)

/-! ## The claim -/

/-- The condition of the author, and if the function or one that it calls signs its return address (`signs`), `CanSign`, as in `WorksSigned`. -/
def signsToo {blocks : List Block} {arrays : List ArrayArg} (signs : Bool) (allowed : Args → Ins blocks → Rows arrays → Prop) :
    State → Ins blocks → Rows arrays → Prop :=
  fun s xs ys => (signs = true → Claim.CanSign s) ∧ allowed (argsOf s) xs ys

/-- `WorksWith` for a function with a stack guard. It holds for EVERY place `guard` of the guard, a multiple of 8, not 0 and ending at or below 2^55 (`FileData`),
and for EVERY value `v` in it.

`allowed`, `stack`, `steps` and `value` get x0 to x7 and what the arguments point to, NOT the state. The state has the guard in its memory, and a model that got
it could read the guard there. So the result, what the model says about memory, and `steps`, if it is given, can't depend on the guard, unless one of the areas
described for the caller contains the guard or its slot.

NOT said: that the guard would catch a write past an array; that every write stays inside its array (one inside the function's own stack that touches neither the copy
of the guard nor a number used later does not contradict this); that the guard is random or secret, or that no copy of it stays behind in the stack or in a
register; anything about the code of `__stack_chk_fail` (these runs do not call it); anything about a call that is INTERRUPTED, or during which another thread, a
signal handler or a device changes the slot or the guard.

The list of assumed functions is empty and must stay empty: `Assumed` counts its places from the same number as the tables, and that is 0 here. -/
def WorksGuarded (signs : Bool) (slot : Nat) (base : BitVec 64) (data : List Constant) (f : Claim.Code) (reaches : List Claim.Code)
    (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat)
    (answer : Answer) (results : List RegBits) (allowed : Args → Ins blocks → Rows arrays → Prop) (stack : Args → Ins blocks → Rows arrays → Nat)
    (steps : Option (Args → Ins blocks → Rows arrays → Nat))
    (value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ guard v : BitVec 64, guard.toNat % 8 = 0 →
    WorksWith [] 0 (guardedData base slot guard v data) f reaches blocks arrays inputs meet free18 kept answer results
      (signsToo signs allowed) (fun s => stack (argsOf s)) (steps.map fun k s => k (argsOf s)) (fun s => value (argsOf s))

/-! ## The certificate -/

/-- What the file alone must meet. With a slot too far away `FileData` would be false, and the claim empty. Loads of 8 bytes need a multiple of 8. A table shares no
byte with the slot: the file does not say what stands there. -/
def guardedSound (slot : Nat) (data : List Constant) : Bool :=
  constantsSound data && decide (slot ≠ 0) && slot % 8 == 0 && decide (slot + 8 ≤ 2^54) &&
    data.all fun c => decide (c.at_ + c.bytes.length ≤ slot) || decide (slot + 8 ≤ c.at_)

/-- What the example call must meet beside the conditions of the claim: `SmallWith`, with the slot and the guard counted in, and called functions, too.

The certificate has ONE example, for one load address. Moved to another one it is an example there, unless something that moves with the file (the functions, the
slot, the tables) then meets something that does not (the areas of the caller, its stack, its return address, THE GUARD). The sizes count once for each pair:
`reaches + data + 2` things move, `blocks + arrays + 3` stay. With at most 17 of the first, 67 of the second and the weighted sum at most `most = 2^23`, at most
`2048 + 17 * 67 = 3,187` load addresses are ruled out. Linux chooses from at least `2^18` with pages of 4,096 bytes. With pages of 65,536 bytes these are 1,267
of at least `2^14`. This argument is not proved in Lean. -/
def SmallGuarded (signs : Bool) (data : List Constant) (fs : List Claim.Code) (blocks : List Block) (arrays : List ArrayArg)
    (allowed : Args → Ins blocks → Rows arrays → Prop) (stack : Args → Ins blocks → Rows arrays → Nat) : State → Ins blocks → Rows arrays → Prop :=
  fun s xs ys => signsToo signs allowed s xs ys ∧ fs.length + data.length ≤ 16 ∧
    (fs.length + data.length + 1) * (stack (argsOf s) xs ys + ((areas s blocks xs ++ arrayAreas s arrays ys).map (·.size)).sum + 8) +
      (blocks.length + arrays.length + 3) * ((fs.map (4 * ·.text.count)).sum + (data.map (·.bytes.length)).sum + 8) ≤ most

/-- The guard shares no byte with the slot or with a table. Only the example needs it: the two could contradict each other. -/
def GuardAlone (base : BitVec 64) (slot : Nat) (guard : BitVec 64) (data : List Constant) : Prop :=
  ∀ a ∈ constantAreas 0 (⟨base.toNat + slot, bytes8 guard⟩ :: data.map (Constant.placed base)), Versions.Apart guard 8 a.start a.size

/-- One call for one load address meets every condition together, and it is an ordinary one: see `SatisfiableWith`. -/
def SatisfiableGuarded (signs : Bool) (slot : Nat) (data : List Constant) (f : BitVec 64 → Claim.Code) (reaches : BitVec 64 → List Claim.Code)
    (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (allowed : Args → Ins blocks → Rows arrays → Prop) (stack : Args → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ base guard v : BitVec 64, Placed base ∧ guard.toNat % 8 = 0 ∧ GuardAlone base slot guard data ∧
    OutsideCode 0 (guardedData base slot guard v data) (f base :: reaches base) ∧
    SatisfiableWith [] 0 (guardedData base slot guard v data) (f base) (reaches base) blocks arrays inputs meet
      (SmallGuarded signs data (f base :: reaches base) blocks arrays allowed stack) (fun s => stack (argsOf s)) maxStack

/-- Everything that must be proved about one function with a stack guard. `f` and `reaches` get the load address. Nothing else does, so nothing else can depend on it.
Outside Lean acceptance compares the functions and the tables with the program file, and `slot` with the relocation for `__stack_chk_guard`. -/
structure CertifiedGuarded (signs : Bool) (slot : Nat) (data : List Constant) (f : BitVec 64 → Claim.Code) (reaches : BitVec 64 → List Claim.Code)
    (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat)
    (answer : Answer) (results : List RegBits) (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : Args → Ins blocks → Rows arrays → Prop) (stack : Args → Ins blocks → Rows arrays → Nat) (maxStack : Nat)
    (steps : Option (Args → Ins blocks → Rows arrays → Nat))
    (value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  /-- The conditions name only x0 to x7, and at most 64 blocks and arrays: see `most`. -/
  byArguments : Memory.byArguments blocks arrays inputs = true
  guardedSound : Memory.guardedSound slot data = true
  /-- Neither the slot nor a table shares a byte with the function or with one that it reaches. -/
  outsideCode : ∀ base, Placed base → OutsideCode base (⟨slot, bytes8 0⟩ :: data) (f base :: reaches base)
  aligned : ∀ base, ((f base).aligned && (reaches base).all Code.aligned) = true
  /-- Beside the slot and the guard no array at any address: see `dataAligned` in `CertifiedWith`. -/
  dataAligned : arrays.any ArrayArg.anyAddress = false
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → allowed (argsOf s) xs ys → stack (argsOf s) xs ys ≤ maxStack ∧ stack (argsOf s) xs ys % 16 = 0
  told : answer.untold = anyOf
  shiftsTold : shifted blocks arrays = shifts
  satisfiable : SatisfiableGuarded signs slot data f reaches blocks arrays inputs meet allowed stack maxStack
  works : Claim.Anywhere fun base =>
    WorksGuarded signs slot base data (f base) (reaches base) blocks arrays inputs meet free18 kept answer results allowed stack steps value

/-! ## Facts for the reader -/

theorem from_zero (a : Nat) : (0 : BitVec 64) + BitVec.ofNat 64 a = BitVec.ofNat 64 a := BitVec.zero_add _
theorem Constant.placed_start (base : BitVec 64) (c : Constant) : (c.placed base).start 0 = c.start base := by
  unfold Constant.placed Constant.start
  rw [from_zero, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
/-- The tables are the same condition as in `WorksWith`. -/
theorem fileData_placed {s : State} {base : BitVec 64} {data : List Constant} :
    FileData s 0 (data.map (Constant.placed base)) ↔ FileData s base data := by
  unfold FileData
  simp only [List.forall_mem_map, Constant.placed_start]
  have z : (0 : BitVec 64).toNat = 0 := rfl
  simp only [Constant.placed, z, Nat.zero_add]
/-- And they are the same areas: what may be read, and what must lie apart. -/
theorem constantAreas_placed (base : BitVec 64) (data : List Constant) : constantAreas 0 (data.map (Constant.placed base)) = constantAreas base data := by
  unfold constantAreas
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, Constant.placed_start]
  rfl
theorem slot_start (base : BitVec 64) (slot : Nat) (b : List (BitVec (1 * 8))) : (⟨base.toNat + slot, b⟩ : Constant).start 0 = base + BitVec.ofNat 64 slot := by
  unfold Constant.start
  rw [from_zero, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem guard_start (guard : BitVec 64) (b : List (BitVec (1 * 8))) : (⟨guard.toNat, b⟩ : Constant).start 0 = guard := by
  unfold Constant.start
  rw [from_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
/-- The three kinds of areas stand where they should, wherever the guard is. -/
theorem guardedAreas (base : BitVec 64) (slot : Nat) (guard v : BitVec 64) (data : List Constant) :
    constantAreas 0 (guardedData base slot guard v data) = ⟨false, base + BitVec.ofNat 64 slot, 8⟩ :: ⟨false, guard, 8⟩ :: constantAreas base data := by
  rw [← constantAreas_placed base data]
  simp only [guardedData, constantAreas, List.map_cons, slot_start, guard_start]
  rfl

/-! ## For proofs -/

theorem bytes8_word (n : Nat) (x : BitVec 64) : (⟨n, bytes8 x⟩ : Constant).word 0 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have byte := Versions.pack_byte (fun j => (bytes8 x)[0 + j]?.getD 0) (i := i / 8) (n := 8) (by omega)
  have bit := congrArg (fun b => b.getLsbD (i % 8)) byte
  have small : i / 8 < 8 := by omega
  simp only [bytes8, Nat.zero_add, List.getElem?_map, List.getElem?_range small, Option.map_some, Option.getD_some, BitVec.getLsbD_extractLsb',
    show i % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at bit
  exact bit

/-- At the call the slot holds the address of the guard, and the guard holds `v`. -/
theorem guarded_reads {s : State} {base : BitVec 64} {slot : Nat} {guard v : BitVec 64} {data : List Constant}
    (h : FileData s 0 (guardedData base slot guard v data)) :
    ReadOK s (memory s) (base + BitVec.ofNat 64 slot) 8 guard ∧ ReadOK s (memory s) guard 8 v := by
  have a := h.read (c := ⟨base.toNat + slot, bytes8 guard⟩) (by simp [guardedData]) (o := 0) (k := 8) (by simp [bytes8]) (V := memory s) fun _ _ => rfl
  have b := h.read (c := ⟨guard.toNat, bytes8 v⟩) (by simp [guardedData]) (o := 0) (k := 8) (by simp [bytes8]) (V := memory s) fun _ _ => rfl
  rw [slot_start, bytes8_word, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
  rw [guard_start, bytes8_word, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b
  exact ⟨a, b⟩

/-- A function without calls that takes numbers in registers and returns a number: a proof of `Claim.Guarded` for its place in memory, by the rules of `StackGuard`,
gives the claim of this file. So the two say the same about such a function, and `slot` is counted from the load address here. -/
theorem WorksGuarded.ofGuarded {bits kept result frame slot : Nat} {f : Claim.Code} {base : BitVec 64} {steps : Args → Nat} {value : Args → BitVec bits}
    (small : bits = 64 ∨ bits = 32 ∨ bits = 16 ∨ bits = 8) (used : frame ≠ 0)
    (h : Claim.Guarded bits f kept result frame (base + BitVec.ofNat 64 slot) (fun x => steps fun r => x r) (fun x => value fun r => x r)) :
    WorksGuarded false slot base [] f [] [] [] [] [] false kept (.bits result 0 bits) [] (fun _ _ _ => True) (fun _ _ _ => frame)
      (some fun x _ _ => steps x) (fun x _ _ => (value x, (), ())) := by
  intro guard v eight plan E s l good det start _ file _ xs _ ys _ _
  dsimp only
  intro given sep low lr
  obtain ⟨atSlot, atGuard⟩ := guarded_reads file
  obtain ⟨grant, room, top, lane⟩ := given used
  have areas_ : constantAreas 0 (guardedData base slot guard v []) = [⟨false, base + BitVec.ofNat 64 slot, 8⟩, ⟨false, guard, 8⟩] := guardedAreas ..
  rw [areas_] at sep ⊢
  change ApartAll [] [⟨true, below s frame, frame⟩, ⟨false, base + BitVec.ofNat 64 slot, 8⟩, ⟨false, guard, 8⟩] at sep
  have away1 : Versions.Apart (below s frame) frame (base + BitVec.ofNat 64 slot) 8 := by
    rcases sep 0 1 (by show 0 < 3; decide) (by show 1 < 3; decide) (by decide) with h | h | h | h
    · exact nomatch h.1
    · exact h
    · exact nomatch h.1
    · exact nomatch h
  have away2 : Versions.Apart (below s frame) frame guard 8 := by
    rcases sep 0 2 (by show 0 < 3; decide) (by show 2 < 3; decide) (by decide) with h | h | h | h
    · exact nomatch h.1
    · exact h
    · exact nomatch h.1
    · exact nomatch h
  obtain ⟨t, path, log, stop, g, V, last, same, effect, val⟩ :=
    h guard v plan E s l good det start grant ⟨room, top, lane⟩ eight ⟨atSlot, away1⟩ ⟨atGuard, away2⟩ low lr
  refine ⟨t, path, log.widen fun q hq => ?_, stop, g, V, last, same, ?_, ?_, ?_, trivial, trivial⟩
  · rcases hq with hq | hq | hq
    · exact ⟨⟨true, below s frame, frame⟩, List.mem_cons_self .., hq⟩
    · exact ⟨⟨false, base + BitVec.ofNat 64 slot, 8⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩
    · exact ⟨⟨false, guard, 8⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq⟩
  · exact (slice_reg g result bits small).trans val
  · intro _ no; exact nomatch no
  · intro q far
    have out : ¬ bytes (below s frame) frame q := far _ (List.mem_cons_self ..) rfl
    refine effect q (Nat.le_of_not_lt fun lt => out ⟨(q - below s frame).toNat, lt, ?_⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact (BitVec.sub_add_cancel _ _).symm
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
