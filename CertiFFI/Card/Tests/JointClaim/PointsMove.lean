/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.WorksRules
/-! # A pointer into a file that is loaded anywhere: what is refused
With `points` an argument or a field holds an address of the file. Each header here names a number for that pointer in another way, or describes something that hangs on it. At a fixed address they are sound; at any address `pointsFree` refuses them. The conditions of the author are refused by `HoldsMoved`.
Only headers and conditions: no certificate, and no call. -/
noncomputable section
namespace CertiFFI.Card.Tests.PointsMove
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000

/-- One instruction, `ret`, at 0x264 in the file. -/
def code (base : BitVec 64) : Code := ⟨base + 0x264#64, ⟨0, 1, fun _ => 0xD65F03C0, fun _ => .ret ⟨30⟩, fun i => (Listing.Op.ret ⟨30⟩).indices i⟩, fun _ => 1⟩
/-- x0 points to 16 bytes; the second 8 are the pointer. -/
abbrev box (valid : Ranges := []) : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, valid⟩], .read, false, false⟩
abbrev field : Place := .stored (.reg 0) 8
abbrev inField : Header := { code := code, blocks := [box], points := [(field, 0x264)], free18 := true, kept := 18, answer := .void }
abbrev inRegister : Header := { code := code, points := [(.reg 0, 0x264)], free18 := true, kept := 18, answer := .void }
/-- Sound as before, and refused for a file at any address. -/
def Refused (h : Header) (n : Nat := 0) : Prop := h.sound n = true ∧ h.pointsFree = false

/-! ## Right ones pass -/
theorem right_field : inField.sound 0 = true ∧ inField.pointsFree = true := by decide +kernel
theorem right_register : inRegister.sound 0 = true ∧ inRegister.pointsFree = true := by decide +kernel
/-- An array in the same struct, behind the pointer, with a length from the first field. -/
theorem right_array : (fun h : Header => h.sound 0 = true ∧ h.pointsFree = true) { inField with arrays := [⟨1, .reg 1, .stored (.reg 0) 0 8, .read⟩] } := by decide +kernel

/-! ## A number for the pointer -/
theorem range_register : Refused { inRegister with inputs := [⟨0, 0, 64, [(0x80000264, 0x80000264)]⟩] } := by unfold Refused; decide +kernel
theorem range_field : Refused { inField with blocks := [box [(0x80000264, 0x80000264)]] } := by unfold Refused; decide +kernel
theorem second_block : Refused { inField with blocks := [box, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] } := by unfold Refused; decide +kernel
theorem length_from_it : Refused { inField with arrays := [⟨1, .reg 1, .computed (.stored (.reg 0) 8 8 false) 0 1 65536, .read⟩] } := by unfold Refused; decide +kernel
theorem count_from_it : Refused { inField with structs := [⟨⟨.reg 1, 16, 4, [⟨0, 4, 4, []⟩], .read, false, false⟩, .is (.stored (.reg 0) 8 8), [], false, []⟩] } := by unfold Refused; decide +kernel
theorem ends_at_it : Refused { inField with structs := [⟨⟨.reg 1, 16, 4, [⟨0, 4, 4, []⟩], .read, false, false⟩, .endsAt field, [], false, []⟩] } := by unfold Refused; decide +kernel

/-! ## Something behind the pointer -/
theorem array_behind : Refused { inField with arrays := [⟨1, field, .endAt 1, .read⟩] } := by unfold Refused; decide +kernel
theorem block_behind : Refused { inField with blocks := [box, ⟨field, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] } := by unfold Refused; decide +kernel
/-- The same pointer, written in another way. The header check refuses it at any place, too. -/
theorem block_behind_other : (fun h : Header => h.sound 0 = false ∧ h.pointsFree = false) { inField with blocks := [box, ⟨.stored (.after (.reg 0) 8) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] } := by decide +kernel
theorem coded_behind : Refused { inRegister with coded := [⟨.reg 0, fun _ => none⟩] } := by unfold Refused; decide +kernel

/-- An assumed function that is called through this pointer: it would begin in the file. -/
theorem function_behind : Refused { inRegister with assumed := [{ entry := .behind (.reg 0), room := 64, calls := [0x2000], outside := .system (.takes 0), says := .library .free }] } 64 := by unfold Refused; decide +kernel

/-! ## The conditions of the author -/
def value (h : Header) (_ : h.Seen) (_ : h.Held) (e : End h) : Prop := e.Is none
/-- Two load addresses are enough to refute a condition that names one number. -/
theorem allowed_refused {x : inRegister.Seen} {m : inRegister.Held} : ¬ inRegister.HoldsMoved .anywhere none (fun x _ => x.x 0 = 0x80000264#64) (fun _ _ => 0) (value inRegister) (fun _ _ => []) x m := by
  intro ⟨_, all⟩
  have moved := (all 0x1000#64 { x with x := fun r => if r = 0 then 0x1264#64 else x.x r } m (by unfold Placed; decide)
    ⟨fun p h => by cases List.mem_singleton.mp h; rfl, fun r h => ite_eq_right fun e => h _ (List.mem_singleton.mpr rfl) (by rw [e]; rfl), rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
  exact absurd (show (0x1264#64 : BitVec 64) = 0x80000264#64 from moved) (by decide)
/-- What an honest author writes: not NULL, and a multiple of 4. -/
theorem allowed_right {x : inRegister.Seen} {m : inRegister.Held} (here : x.x 0 ≠ 0 ∧ (x.x 0).toNat % 4 = 0) (ends : ∃ e, value inRegister x m e) :
    inRegister.HoldsMoved .anywhere none (fun x _ => x.x 0 ≠ 0 ∧ (x.x 0).toNat % 4 = 0) (fun _ _ => 0) (value inRegister) (fun _ _ => []) x m := by
  refine .intro here fun base x' m' placed moved => ?_
  have at_ : x'.x 0 = base + BitVec.ofNat 64 0x264 := Option.some.inj (moved.there _ (List.mem_singleton.mpr rfl))
  have n : (x'.x 0).toNat = base.toNat + 0x264 := by
    rw [at_, BitVec.toNat_add]; have := placed.2; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨⟨fun z => ?_, ?_⟩, rfl, rfl, [], ends.imp fun e h => ⟨fun _ => rfl, h, h⟩⟩
  · have := congrArg BitVec.toNat z; rw [n] at this; simp at this
  · have := placed.1; omega
/-- The model may not tie the end to one number, either. -/
theorem value_refused {x : inRegister.Seen} {m : inRegister.Held} : ¬ inRegister.HoldsMoved .anywhere none (fun _ _ => True) (fun _ _ => 0) (fun x _ e => x.x 0 = 0x80000264#64 ∧ e.Is none) (fun _ _ => []) x m := by
  intro ⟨_, all⟩
  obtain ⟨_, _, _, _, e, _, says, _⟩ := all 0x1000#64 { x with x := fun r => if r = 0 then 0x1264#64 else x.x r } m (by unfold Placed; decide)
    ⟨fun p h => by cases List.mem_singleton.mp h; rfl, fun r h => ite_eq_right fun e => h _ (List.mem_singleton.mpr rfl) (by rw [e]; rfl), rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact absurd (show (0x1264#64 : BitVec 64) = 0x80000264#64 from says.1) (by decide)
theorem handed_refused {x : inRegister.Seen} {m : inRegister.Held} (here : x.x 0 = 0x80000264#64) :
    ¬ inRegister.HoldsMoved .anywhere none (fun _ _ => True) (fun _ _ => 0) (value inRegister) (fun x _ => if x.x 0 = 0x80000264#64 then [] else [(0, 1)]) x m := by
  intro ⟨_, all⟩
  have same : (if (0x1264#64 : BitVec 64) = 0x80000264#64 then ([] : List (BitVec 64 × Nat)) else [(0, 1)]) = if x.x 0 = 0x80000264#64 then [] else [(0, 1)] := (all 0x1000#64 { x with x := fun r => if r = 0 then 0x1264#64 else x.x r } m (by unfold Placed; decide)
    ⟨fun p h => by cases List.mem_singleton.mp h; rfl, fun r h => ite_eq_right fun e => h _ (List.mem_singleton.mpr rfl) (by rw [e]; rfl), rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩).2.2.1
  rw [ite_eq_right (by decide), ite_eq_left here] at same
  cases same
/-- In a field: the moved contents are there, so the condition isn't empty. -/
theorem field_moves (base : BitVec 64) (x : inField.Seen) (m : inField.Held) : ∃ m', inField.MovedTo base x x m m' :=
  ⟨{ m with blocks := ((m.blocks.1.1, #v[base + BitVec.ofNat 64 0x264], ()), ()) }, fun p h => by cases List.mem_singleton.mp h; exact congrArg some (BitVec.setWidth_eq _),
    fun _ _ => rfl, rfl, rfl, ⟨⟨fun _ => rfl, fun h => absurd h (by decide), trivial⟩, trivial⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Without `points` the condition is `allowed`, word for word. -/
theorem without (h : Header) (none_ : h.points = []) {load : Load} {ends : Option (Fin h.exits.length)} {allowed : h.Seen → h.Held → Prop} {stack : h.Seen → h.Held → Nat} {value : h.Seen → h.Held → End h → Prop} {handed : h.Seen → h.Held → List (BitVec 64 × Nat)}
    (x : h.Seen) (m : h.Held) : h.HoldsMoved load ends allowed stack value handed x m ↔ allowed x m := by
  unfold Header.HoldsMoved; rw [none_]

/-! ## Blocks that the caller hands over count as things that stay -/
theorem huge_refused (base : BitVec 64) (s : State) (m : inRegister.Held) : ¬ inRegister.Small base s 0 m [(0x100000000#64, 2^50)] := by
  intro h
  have big : 2^50 ≤ (inRegister.staying s 0 m [(0x100000000#64, 2^50)]).sum := by
    simp only [Header.staying, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have one : 1 ≤ (inRegister.moving base).length := by simp only [Header.moving, List.map_cons, List.length_append, List.length_cons]; omega
  have low := Nat.mul_le_mul one big
  have high := h.2
  have : most = 2^23 := rfl
  omega

#print axioms allowed_refused
#print axioms allowed_right
#print axioms value_refused
#print axioms handed_refused
#print axioms field_moves
#print axioms without
#print axioms huge_refused
end CertiFFI.Card.Tests.PointsMove
end
