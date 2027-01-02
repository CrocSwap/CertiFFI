/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere
import CertiFFI.Card.Entry.CallSafety.JointOfVars
import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
/-! A finished `WorksGuarded` is a `WorksJoint`: for every place and value of the stack guard and every load address, in both. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame IsaWitness.Std
set_option autoImplicit false

variable {signs : Bool} {slot : Nat} {data : List Constant} {code : BitVec 64 → Code} {reaches : BitVec 64 → List Code} {blocks : List Block} {arrays : List ArrayArg}
  {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}

/-- The header of a function with a stack guard that calls no assumed one. -/
abbrev guardHeader (signs : Bool) (slot : Nat) (data : List Constant) (code : BitVec 64 → Code) (reaches : BitVec 64 → List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) : Header :=
  { signs, code, reaches, data, blocks, arrays, inputs, meet, free18, kept, answer, results, guard := some slot }
/-- The end: the result, the structs, the variables and the arrays are those that the model gives. That all other memory and the kept registers are as before, the claim says by itself. -/
def guardEnd (value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) (x : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Seen)
    (m : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Held) : End (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results) :=
  let out := value x.x m.blocks m.arrays
  .returns ⟨out.1, (), ⟨out.2.1, out.2.2, (), (), (), ()⟩, []⟩

/-- Slot, guard and tables together are what the joint claim keeps in two lists. -/
theorem guarded_file {s : State} {base guard v : BitVec 64} (two : FileData s 0 (guardedData base slot guard v [])) (tables : FileData s base data) : FileData s 0 (guardedData base slot guard v data) := by
  have moved := fileData_placed.mpr tables
  intro c mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact two _ (List.mem_cons_self ..)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact two _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact moved c mem
theorem guarded_split (base guard v : BitVec 64) : constantAreas 0 (guardedData base slot guard v data) = constantAreas 0 (guardedData base slot guard v []) ++ constantAreas base data := by
  rw [guardedAreas, guardedAreas]; rfl

theorem ofGuarded {base : BitVec 64} {allowed : Args → Ins blocks → Rows arrays → Prop} {stack : Args → Ins blocks → Rows arrays → Nat} {steps : Option (Args → Ins blocks → Rows arrays → Nat)}
    {value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (works : WorksGuarded signs slot base data (code base) (reaches base) blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (still : (blocks.any fun b => b.place.hasThread) = false := by rfl) :
    WorksJoint (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results) () base (fun x m => allowed x.x m.blocks m.arrays)
      (fun x m => stack x.x m.blocks m.arrays) (steps.map fun k x m => k x.x m.blocks m.arrays) (exactly (guardEnd value)) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨sign, _, _, ⟨file, _, ⟨eight, two⟩, _, ranges, all, supply, _, _, _, _, _⟩, may, lent, apart, _, _⟩ := prem
  have same : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).allAreas base s hid (stack (argsOf s) m.blocks m.arrays) m ++ [] =
      ⟨true, below s (stack (argsOf s) m.blocks m.arrays), stack (argsOf s) m.blocks m.arrays⟩ ::
        (areas s blocks m.blocks ++ arrayAreas s arrays m.arrays ++ constantAreas 0 (guardedData base slot hid.1 hid.2 data)) := by
    rw [guarded_split]
    simp [Header.allAreas, Header.argumentAreas, Header.structAreas, Header.tables, codedAreas, guardData, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, variableAreas]
  have ran := works hid.1 hid.2 eight plan E s l good det start nofun (guarded_file two (by simpa [Header.tables] using file)) ranges m.blocks all m.arrays supply ⟨sign, may⟩ lent (same ▸ apart)
  dsimp only at ran
  rw [← same] at ran
  have close : ∀ t, (∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧ answer.Holds s g (value (argsOf s) m.blocks m.arrays).1 (lengths arrays m.arrays) ∧ (∀ w ∈ results, w.ok g) ∧
      OthersUnchanged s ((guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).allAreas base s hid (stack (argsOf s) m.blocks m.arrays) m ++ []) V ∧
      BlocksAfter s V blocks m.blocks (value (argsOf s) m.blocks m.arrays).2.1 ∧ ArraysAfter s V arrays m.arrays (value (argsOf s) m.blocks m.arrays).2.2) →
      (false = true → (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Follows base own E (exactly (guardEnd value)) s m []) ∧
        ∃ e, exactly (guardEnd value) ((guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).seen s []) m e ∧
          (false = true → (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Arrives base E s t e) ∧
          (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Holds base s own m (stack (argsOf s) m.blocks m.arrays)
            ((guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).allAreas base s hid (stack (argsOf s) m.blocks m.arrays) m ++ []) [] [] t e :=
    fun t ⟨g, V, at_, keeps, result, bits, others, b, a⟩ => ⟨nofun, _, rfl, nofun, g, V, rfl, at_, keeps, rfl, result, bits, trivial, trivial, others, b, a, trivial, trivial, trivial, trivial⟩
  rw [show (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).inPieces = false from still]
  cases steps with
  | none => exact ended_mono (steps := none) ran close
  | some k => exact ended_mono (steps := some _) ran close

/-! ## The example: the slot and the guard count as written there -/
theorem apart_turn {p q : BitVec 64} {n m : Nat} (h : Versions.Apart p n q m) : Versions.Apart q m p n :=
  CertiFFI.Card.Entry.CallSafety.PathCall.apart_iff.mpr fun j hj ⟨i, hi, e⟩ => CertiFFI.Card.Entry.CallSafety.PathCall.apart_iff.mp h i hi ⟨j, hj, e.symm⟩
theorem apart_far {p q : BitVec 64} {n m : Nat} (hp : p.toNat + n ≤ 2^64) (hq : q.toNat + m ≤ 2^64) (h : p.toNat + n ≤ q.toNat ∨ q.toNat + m ≤ p.toNat) : Versions.Apart p n q m := by
  intro i hi
  have := p.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Two read areas may count as written if they lie apart from each other and from the read areas behind them. All in front of them are written already. -/
theorem two_written {meet : List (Nat × Nat × Meet)} {A T : List Area} {x y : Area} (before : ∀ a ∈ A, a.written = true) (behind : ∀ t ∈ T, t.written = false)
    (xy : Versions.Apart x.start x.size y.start y.size) (xt : ∀ t ∈ T, Versions.Apart x.start x.size t.start t.size) (yt : ∀ t ∈ T, Versions.Apart y.start y.size t.start t.size)
    (h : ApartAll meet (A ++ x :: y :: T)) : ApartAll meet (A ++ { x with written := true } :: { y with written := true } :: T) := by
  have places : (A ++ { x with written := true } :: { y with written := true } :: T).map (fun a => (a.start, a.size)) = (A ++ x :: y :: T).map (fun a => (a.start, a.size)) := by simp
  have at_ : ∀ k (h1 : k < (A ++ { x with written := true } :: { y with written := true } :: T).length) (h2 : k < (A ++ x :: y :: T).length),
      (A ++ { x with written := true } :: { y with written := true } :: T)[k].start = (A ++ x :: y :: T)[k].start ∧
      (A ++ { x with written := true } :: { y with written := true } :: T)[k].size = (A ++ x :: y :: T)[k].size := by
    intro k h1 h2
    have e := congrArg (fun l => l[k]?) places
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact e
  intro i j hi hj lt
  have hi' : i < (A ++ x :: y :: T).length := by simpa using hi
  have hj' : j < (A ++ x :: y :: T).length := by simpa using hj
  by_cases front : i < A.length
  · rw [(at_ i hi hi').1, (at_ i hi hi').2, (at_ j hj hj').1, (at_ j hj hj').2]
    rcases h i j hi' hj' lt with u | u
    · have w := before _ (List.getElem_mem front)
      rw [List.getElem_append_left front, w] at u
      exact absurd u.1 (by decide)
    · exact .inr u
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt front)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show A.length ≤ j by omega)
    simp only [List.length_append, List.length_cons] at hi hj
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    match i', j' with
    | 0, 0 => omega
    | 0, 1 => exact .inr (.inl xy)
    | 0, j' + 2 => exact .inr (.inl (xt _ (List.getElem_mem (by omega))))
    | 1, 0 => omega
    | 1, 1 => omega
    | 1, j' + 2 => exact .inr (.inl (yt _ (List.getElem_mem (by omega))))
    | i' + 2, 0 => omega
    | i' + 2, 1 => omega
    | i' + 2, j' + 2 => exact .inl ⟨behind _ (List.getElem_mem (by omega)), behind _ (List.getElem_mem (by omega))⟩

/-- `SatisfiableGuarded`, but the sizes are counted as the joint claim counts them (`Header.Small`): with the return address among what stays. -/
def SatisfiableSmall (signs : Bool) (slot : Nat) (data : List Constant) (code : BitVec 64 → Code) (reaches : BitVec 64 → List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : Args → Ins blocks → Rows arrays → Prop) (stack : Args → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ base guard v : BitVec 64, Placed base ∧ guard.toNat % 8 = 0 ∧ GuardAlone base slot guard data ∧ OutsideCode 0 (guardedData base slot guard v data) (code base :: reaches base) ∧
    SatisfiableWith [] 0 (guardedData base slot guard v data) (code base) (reaches base) blocks arrays inputs meet
      (fun s xs ys => signsToo signs allowed s xs ys ∧ (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).Small base s (stack (argsOf s) xs ys) ⟨xs, ys, (), (), (), (), ()⟩)
      (fun s => stack (argsOf s)) maxStack

/-- There is no assumption: said by the empty list itself, as in JointOfVars.lean. `nofun` is right too, and a thousand times slower. -/
local macro "nobody_" : term => `(by first | exact fun _ m => absurd m List.not_mem_nil | exact fun _ _ m => absurd m (by simp) | exact fun _ _ _ m => absurd m (by simp) | nofun)

/-- A header that the old claims accept has no variable of the thread, so the premise about the thread register is not there. -/
theorem guardReadable {maxStack : Nat} {s : State} (sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true) :
    (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).threadReadable s True := by
  have still : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).threads = false := noThread_of_sound sound
  unfold Header.threadReadable
  rw [still]
  trivial

/-- The whole certificate, for a program that is loaded at any address. `one`: the example call. `sound`: the header check of the joint claim, by `decide`. -/
theorem certified_ofGuarded {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)} {maxStack : Nat} {allowed : Args → Ins blocks → Rows arrays → Prop} {stack : Args → Ins blocks → Rows arrays → Nat}
    {steps : Option (Args → Ins blocks → Rows arrays → Nat)} {value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (c : CertifiedGuarded signs slot data code reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value)
    (one : SatisfiableSmall signs slot data code reaches blocks arrays inputs meet free18 kept answer results allowed stack maxStack)
    (sound : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).sound maxStack = true) :
    CertifiedJoint (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results) (Choice := Unit) .anywhere .back (fun _ => ()) anyOf shifts
      (fun x m => allowed x.x m.blocks m.arrays) (fun x m => stack x.x m.blocks m.arrays) maxStack (steps.map fun k x m => k x.x m.blocks m.arrays) (fun _ => exactly (guardEnd value)) where
  sound := sound
  settled := nobody_
  fair := fun _ => trivial
  outside := fun base page low => by
    have placed : Placed base := ⟨page, low⟩
    refine ⟨⟨?_, nobody_⟩, nobody_, nobody_⟩
    intro t mem f known
    refine c.outsideCode base placed t ?_ f known
    simpa [Header.tables, or_comm] using mem
  aligned := fun base _ _ => by
    have a := c.aligned base
    simpa [alignedBoth, alignedIn, alignedFor, c.dataAligned] using a
  byArguments := by
    have free : (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).pointsFree = true := rfl
    simpa [Load.anywhere?, free] using c.byArguments
  dataAligned := by simp [c.dataAligned]
  bounded := by
    intro base E s own h m given may
    obtain ⟨_, _, _, _, ranges, all, supply, _, _, _, _, _⟩ := given
    exact c.bounded E s m.blocks m.arrays ranges all supply may
  told := c.told
  shiftsTold := by simpa using c.shiftsTold
  returns := by
    obtain ⟨base, guard, v, placed, eight, alone, clearCode, plan, E, s, xs, ys, l, good, det, start, low, link, file, ranges, all, supply, ⟨⟨sign, may⟩, small⟩, sp, lent, most, full, apart, clear, ordinary, _⟩ := one
    have two : FileData s 0 (guardedData base slot guard v []) := fun t mem => file t (by
      simp only [guardedData, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem.elim .inl fun h => .inr (.inl h))
    have tables : FileData s base data := fileData_placed.mp fun t mem => file t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    refine ⟨(), base, plan, E, s, Own.none, (guard, v), ⟨xs, ys, (), (), (), (), ()⟩, placed, l, good, det, start, low, link, ⟨[], _, fun _ => rfl, rfl, trivial⟩, sign, nobody_, nobody_, trivial, nobody_, nobody_,
      ⟨by simpa [Header.tables] using tables, nobody_, ⟨eight, two⟩, trivial, ranges, all, supply, trivial, trivial, trivial, trivial, guardReadable c.sound⟩, may, sp, lent, most, ?_, fun _ => small, ?_, ?_, nobody_, nobody_, nobody_, fun _ => ⟨?_, ordinary, trivial, trivial, nobody_⟩, nobody_, .nil⟩
    · rw [guarded_split] at apart
      simpa [Header.seen, Joint.seen, Header.allAreas, Header.argumentAreas, Header.structAreas, Header.tables, Header.errnoArea, codedAreas, guardData, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, variableAreas] using apart
    · exact fun t mem f known => clearCode t (by
        simp only [guardData, guardedData, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        exact mem.elim .inl fun h => .inr (.inl h)) f known
    · have slotFile := file ⟨base.toNat + slot, bytes8 guard⟩ (List.mem_cons_self ..)
      have guardFile := file ⟨guard.toNat, bytes8 v⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have eight_ : ∀ w : BitVec 64, (bytes8 w).length = 8 := fun w => by simp [bytes8]
      have slotLow : base.toNat + slot + 8 ≤ 2^55 := by have := slotFile.2.1; simpa [eight_] using this
      have slotAt : (base + BitVec.ofNat 64 slot).toNat = base.toNat + slot := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have fromGuard : ∀ a ∈ (⟨false, base + BitVec.ofNat 64 slot, 8⟩ : Area) :: constantAreas base data, Versions.Apart guard 8 a.start a.size := by
        intro a mem
        refine alone a ?_
        rw [constantAreas, List.map_cons, ← constantAreas, constantAreas_placed, slot_start, eight_]
        exact mem
      have slotTables : ∀ a ∈ constantAreas base data, Versions.Apart (base + BitVec.ofNat 64 slot) 8 a.start a.size := by
        intro a mem
        obtain ⟨t, mt, rfl⟩ := List.mem_map.mp mem
        have g := c.guardedSound
        simp only [Memory.guardedSound, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at g
        have away := g.2 t mt
        have room := (tables t mt).2.1
        have at_ : (t.start base).toNat = base.toNat + t.at_ := by unfold Constant.start; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        exact apart_far (by rw [slotAt]; omega) (by show (t.start base).toNat + t.bytes.length ≤ _; rw [at_]; omega) (by show _ ≤ (t.start base).toNat ∨ (t.start base).toNat + t.bytes.length ≤ _; rw [at_, slotAt]; omega)
      rw [guardedAreas] at clear
      have up := two_written (A := ⟨true, below s (stack (argsOf s) xs ys), stack (argsOf s) xs ys⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys).map (fun a => { a with written := true }))
        (T := constantAreas base data) (x := ⟨false, base + BitVec.ofNat 64 slot, 8⟩) (y := ⟨false, guard, 8⟩)
        (by intro a mem; rcases List.mem_cons.mp mem with rfl | mem
            · rfl
            · obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem; rfl)
        (by intro a mem; obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem; rfl) (apart_turn (fromGuard _ (List.mem_cons_self ..))) slotTables (fun t mem => fromGuard t (List.mem_cons_of_mem _ mem)) (by simpa using clear)
      have two_ : constantAreas 0 (guardedData base slot guard v []) = [⟨false, base + BitVec.ofNat 64 slot, 8⟩, ⟨false, guard, 8⟩] := guardedAreas ..
      have tables_ : guardData base (some slot) (guard, v) = guardedData base slot guard v [] := rfl
      simp only [Header.seen, Joint.seen, Header.argumentAreas, Header.tables, Header.errnoArea, codedAreas, tables_, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, variableAreas]
      rw [two_]
      simpa using up
    · simpa [Header.argumentAreas, codedAreas] using full
  leaves := nobody_
  pointers := nobody_
  uncounted := by rw [show (guardHeader signs slot data code reaches blocks arrays inputs meet free18 kept answer results).inPieces = false from noThread_of_sound c.sound]; rfl
  works := fun _ base page low => ofGuarded (c.works base page low) (noThread_of_sound c.sound)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
