/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.WorksRules
/-! WRONG STATEMENTS about a file that is loaded at any address, with a pointer into the same file (`points`): places where a premise ties the load address: with it the claim speaks of one load address, or only of low ones.
`sound` takes each of these headers. What refuses them for a file at any address is `pointsFree`, or `HoldsMoved` in the example; each part says which. Only the premises are looked at here: no certificate. -/
noncomputable section
namespace CertiFFI.Card.Tests.PointsPlaces
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000

/-- One instruction, `ret`, at 0x264 in the file. -/
def code (base : BitVec 64) : Code := ⟨base + 0x264#64, ⟨0, 1, fun _ => 0xD65F03C0, fun _ => .ret ⟨30⟩, fun i => (Listing.Op.ret ⟨30⟩).indices i⟩, fun _ => 1⟩

/-! ## A length that is read from the pointer's own field -/
namespace Length
abbrev first : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
/-- As many bytes at x1 as 65,536 times the number in the field at offset 8. That field holds the address of our function. -/
abbrev table : ArrayArg := ⟨1, .reg 1, .computed (.stored (.reg 0) 8 8 false) 0 1 65536, .read⟩
abbrev header : Header := { code := code, blocks := [first], arrays := [table], points := [(.stored (.reg 0) 8, 0x264)], free18 := true, kept := 18, answer := .void }
theorem refused : header.sound 0 = true ∧ header.pointsFree = false := by decide +kernel
/-- No call meets the premises at a load address of 2^40 or above, whatever `allowed` says. -/
theorem only_low {base : BitVec 64} {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held} (given : header.given base E s own h m) (placed : base.toNat < 2^54) : base.toNat < 2^40 := by
  have here : (Place.stored (.reg 0) 8).address s = base + BitVec.ofNat 64 0x264 := given.2.1 _ (List.mem_cons_self ..)
  have there : ArrayGiven table E s m.arrays.1 := given.2.2.2.2.2.2.1.1
  have count := there.count
  have low := there.low
  have none_zero : arg 64 s 0 ≠ 0 := (show BlockGiven first E s m.blocks.1 from given.2.2.2.2.2.1.1).some
  have field : number (memory s) (arg 64 s 0 + BitVec.ofNat 64 8) 8 = base + BitVec.ofNat 64 0x264 := by
    have e := here
    change (if arg 64 s 0 = 0 then 0 else number (memory s) (arg 64 s 0 + BitVec.ofNat 64 8) 8) = _ at e
    rwa [ite_eq_right none_zero] at e
  have size : (base + BitVec.ofNat 64 0x264).toNat = base.toNat + 0x264 := by rw [BitVec.toNat_add]; simp; omega
  simp only [table, Amount.length, Amount.value, Place.address, ite_eq_right none_zero, field, size, Bool.false_eq_true, if_false] at count
  simp only [table] at low
  omega
end Length

/-! ## An array that begins where a number in memory says, and this number is the pointer's own field -/
namespace Begins
abbrev first : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
/-- 4 bytes, as many bytes behind x1 as the field at offset `o` says. The field at offset 8 holds the address of our function. -/
abbrev header (o : Nat) : Header := { code := code, blocks := [first], arrays := [⟨1, .plus (.reg 1) (.reg 0) o 8, .fixed 4, .read⟩], points := [(.stored (.reg 0) 8, 0x264)], free18 := true, kept := 18, answer := .void }
theorem refused : (header 8).sound 0 = true ∧ (header 8).pointsFree = false := by decide +kernel
/-- With the number in the other field nothing hangs on the load address. -/
theorem taken : (header 0).sound 0 = true ∧ (header 0).pointsFree = true := by decide +kernel
end Begins

/-! ## The blocks that the caller hands over -/
namespace Handed
abbrev free : Assumption := { entry := .at_ 0x1000, room := 64, calls := [0x2000], outside := .system (.takes 0), says := .library .free }
abbrev header : Header := { code := code, points := [(.reg 0, 0x264)], assumed := [free], free18 := true, kept := 18, answer := .void }
theorem taken : header.sound 64 = true ∧ header.pointsFree = true := by decide +kernel
/-- With any other number in x0 the caller must hand over a block at address 0. There is none. -/
def handed (x : header.Seen) (_ : header.Held) : List (BitVec 64 × Nat) := if x.x 0 = 0x80000264#64 then [] else [(0, 1)]
/-- At every other load address no call meets the premises, whatever `allowed` says. -/
theorem only_there {models : Models header.assumed} {allowed : header.Seen → header.Held → Prop} {stack : header.Seen → header.Held → Nat} {base : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held}
    (prem : header.Premises models base allowed stack plan E s own h m (header.handed (handed (header.seen s) m))) : base = 0x80000000#64 := by
  obtain ⟨_, _, _, given, _, _, _, _, _, heap, _⟩ := prem
  have heap := (heap rfl).1.given
  have here : arg 64 s 0 = base + BitVec.ofNat 64 0x264 := given.2.1 _ (List.mem_cons_self ..)
  have number : arg 64 s 0 = 0x80000264#64 := by
    by_cases e : (header.seen s).x 0 = 0x80000264#64
    · exact e
    · refine absurd rfl (heap (0, 1) ?_).1
      show (0, 1) ∈ handed (header.seen s) m
      rw [handed, ite_eq_right e]
      exact List.mem_cons_self ..
  have back : base = base + BitVec.ofNat 64 0x264 - BitVec.ofNat 64 0x264 := (BitVec.add_sub_cancel base _).symm
  rw [back, ← here, number]; decide
/-- So the example is refused, wherever it stands: moved to 0x1000 the call would have to hand over the block at 0, and moved to 0x80000000 none. -/
theorem refused {allowed : header.Seen → header.Held → Prop} {stack : header.Seen → header.Held → Nat} {value : header.Seen → header.Held → End header → Prop} {x : header.Seen} {m : header.Held} :
    ¬ header.HoldsMoved .anywhere none allowed stack value handed x m := by
  intro ⟨_, all⟩
  have at_ (base n : BitVec 64) (placed : Placed base) (here : n = base + BitVec.ofNat 64 0x264) : (if n = 0x80000264#64 then ([] : List (BitVec 64 × Nat)) else [(0, 1)]) = handed x m :=
    (all base { x with x := fun r => if r = 0 then n else x.x r } m placed
      ⟨fun p h => by cases List.mem_singleton.mp h; exact congrArg some here, fun r h => ite_eq_right fun e => h _ (List.mem_singleton.mpr rfl) (by rw [e]; rfl), rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩).2.2.1
  have low := at_ 0x1000#64 0x1264#64 (by unfold Placed; decide) (by decide)
  have there := at_ 0x80000000#64 0x80000264#64 (by unfold Placed; decide) (by decide)
  rw [ite_eq_right (by decide)] at low
  rw [ite_eq_left rfl] at there
  exact absurd (low.trans there.symm) (by simp)
end Handed

/-! ## An array that begins at the pointer and ends at a register -/
namespace EndAt
abbrev first : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
abbrev table : ArrayArg := ⟨1, .stored (.reg 0) 8, .endAt 1, .read⟩
abbrev header : Header := { code := code, blocks := [first], arrays := [table], points := [(.stored (.reg 0) 8, 0x264)], free18 := true, kept := 18, answer := .void }
theorem refused : header.sound 0 = true ∧ header.pointsFree = false := by decide +kernel
/-- No word about the pointer itself. -/
def allowed (x : header.Seen) (m : header.Held) : Prop := x.x 1 = 0x80000268#64 ∧ m.arrays.1.length = 4
theorem only_there {base : BitVec 64} {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held} (given : header.given base E s own h m) (may : allowed (header.seen s) m) : base = 0x80000000#64 := by
  have here : (Place.stored (.reg 0) 8).address s = base + BitVec.ofNat 64 0x264 := given.2.1 _ (List.mem_cons_self ..)
  have there : ArrayGiven table E s m.arrays.1 := given.2.2.2.2.2.2.1.1
  have count : arg 64 s 1 = (Place.stored (.reg 0) 8).address s + BitVec.ofNat 64 (1 * m.arrays.1.length) := there.count
  have last : arg 64 s 1 = 0x80000268#64 := may.1
  rw [may.2, here, last] at count
  have n := congrArg BitVec.toNat count
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at n
  apply BitVec.eq_of_toNat_eq
  have := base.isLt
  simp only [BitVec.toNat_ofNat]
  omega
end EndAt

/-! ## An array of structs that ends at the pointer, and one whose number is read from its bytes -/
namespace StructEnd
abbrev first : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
abbrev row : Block := ⟨.reg 1, 16, 4, [⟨0, 4, 4, []⟩], .read, false, false⟩
abbrev rows : StructArray := ⟨row, .endsAt (.stored (.reg 0) 8), [], false, []⟩
abbrev header : Header := { code := code, blocks := [first], structs := [rows], points := [(.stored (.reg 0) 8, 0x264)], free18 := true, kept := 18, answer := .void }
theorem refused : header.sound 0 = true ∧ header.pointsFree = false := by decide +kernel
def allowed (x : header.Seen) (m : header.Held) : Prop := x.x 1 = 0x80000244#64 ∧ m.structs.1.length = 2
theorem only_there {base : BitVec 64} {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held} (given : header.given base E s own h m) (may : allowed (header.seen s) m) : base = 0x80000000#64 := by
  have here : (Place.stored (.reg 0) 8).address s = base + BitVec.ofNat 64 0x264 := given.2.1 _ (List.mem_cons_self ..)
  have there : StructsGiven rows E s m.structs.1 := given.2.2.2.2.2.2.2.2.2.2.1.1
  have count : (Place.stored (.reg 0) 8).address s = (Place.after (.reg 1) (16 * m.structs.1.length)).address s := there.count
  have begin_ : arg 64 s 1 = 0x80000244#64 := may.1
  rw [may.2, here] at count
  simp only [Place.address, begin_] at count
  have back : base = base + BitVec.ofNat 64 0x264 - BitVec.ofNat 64 0x264 := (BitVec.add_sub_cancel base _).symm
  rw [back, count]; decide
end StructEnd
namespace StructCount
abbrev rows : StructArray := ⟨StructEnd.row, .is (.stored (.reg 0) 8 8), [], false, []⟩
abbrev header : Header := { code := code, blocks := [StructEnd.first], structs := [rows], points := [(.stored (.reg 0) 8, 0x264)], free18 := true, kept := 18, answer := .void }
theorem refused : header.sound 0 = true ∧ header.pointsFree = false := by decide +kernel
end StructCount

/-! ## What the model says about the end -/
namespace Value
abbrev header : Header := { code := code, points := [(.reg 0, 0x264)], exits := [⟨0x1000, .void⟩], free18 := true, kept := 18, answer := .void }
theorem taken : header.sound 0 = true ∧ header.pointsFree = true := by decide +kernel
/-- It returns for one number in x0, and for each other it leaves. -/
def value (x : header.Seen) (_ : header.Held) (e : End header) : Prop := if x.x 0 = 0x80000264#64 then e.Is none else e.Is (some ⟨0, by decide⟩)
/-- So the call that returns, which `Example` asks for, is there at one load address only. -/
theorem only_there {base : BitVec 64} {E : Env} {s : State} {own : Own} {h : Hidden header.guard} {m : header.Held} (given : header.given base E s own h m)
    (some_ : ∃ replies e, value (header.seen s replies) m e ∧ e.Is none) : base = 0x80000000#64 := by
  obtain ⟨replies, e, says, back⟩ := some_
  have here : arg 64 s 0 = base + BitVec.ofNat 64 0x264 := given.2.1 _ (List.mem_cons_self ..)
  have number : arg 64 s 0 = 0x80000264#64 := by
    by_cases c : (header.seen s replies).x 0 = 0x80000264#64
    · exact c
    · rw [value, ite_eq_right c] at says
      cases e <;> first | exact says.elim | exact back.elim
  have same : base = base + BitVec.ofNat 64 0x264 - BitVec.ofNat 64 0x264 := (BitVec.add_sub_cancel base _).symm
  rw [same, ← here, number]; decide
/-- So the example is refused: moved to 0x1000 the call leaves. -/
theorem refused {allowed : header.Seen → header.Held → Prop} {stack : header.Seen → header.Held → Nat} {handed : header.Seen → header.Held → List (BitVec 64 × Nat)} {x : header.Seen} {m : header.Held} :
    ¬ header.HoldsMoved .anywhere none allowed stack value handed x m := by
  intro ⟨_, all⟩
  obtain ⟨_, _, _, _, e, _, says, back⟩ := all 0x1000#64 { x with x := fun r => if r = 0 then 0x1264#64 else x.x r } m (by unfold Placed; decide)
    ⟨fun p h => by cases List.mem_singleton.mp h; rfl, fun r h => ite_eq_right fun e => h _ (List.mem_singleton.mpr rfl) (by rw [e]; rfl), rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have other : ¬ (0x1264#64 : BitVec 64) = 0x80000264#64 := by decide
  change (if (0x1264#64 : BitVec 64) = 0x80000264#64 then e.Is none else e.Is (some ⟨0, by decide⟩)) at says
  rw [ite_eq_right other] at says
  cases e <;> first | exact says.elim | exact back.elim
end Value

#print axioms Length.only_low
#print axioms Handed.only_there
#print axioms EndAt.only_there
#print axioms StructEnd.only_there
#print axioms StructCount.refused
#print axioms Handed.refused
#print axioms Value.refused
#print axioms Value.only_there
end CertiFFI.Card.Tests.PointsPlaces
end
