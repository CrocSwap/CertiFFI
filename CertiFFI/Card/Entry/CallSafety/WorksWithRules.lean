/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWith

/-! `WorksWith` and `CertifiedWith` against `Works` and `Certified`. Not trusted: the kernel checks it. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {base : BitVec 64} {data : List Constant} {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
  {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {anyOf : List (Slice × Ranges)}
  {shifts : List (Root × Nat × Nat)} {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
  {maxStack : Nat} {steps : Option (State → Ins blocks → Rows arrays → Nat)}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- Without a premise and without constants it is exactly `Works`. -/
theorem worksWith_nil : WorksWith [] base [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value ↔
    Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := by
  constructor
  · intro h plan E s a b c d
    have h := h plan E s a b c d nofun nofun
    simpa only [constantAreas, List.map_nil, List.append_nil, List.map_nil, EndedLibrary] using h
  · intro h plan E s a b c d _ _
    have h := h plan E s a b c d
    simpa only [constantAreas, List.map_nil, List.append_nil, List.map_nil, EndedLibrary] using h

theorem satisfiableWith_nil : SatisfiableWith [] base [] f reaches blocks arrays inputs meet allowed stack maxStack ↔
    Satisfiable f reaches blocks arrays inputs meet allowed stack maxStack := by
  constructor
  · rintro ⟨plan, E, s, xs, ys, a1, a2, a3, a4, a5, a6, _, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _⟩
    refine ⟨plan, E, s, xs, ys, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_, ?_, a17⟩
    · simpa only [constantAreas, List.map_nil, List.append_nil] using a15
    · simpa only [constantAreas, List.map_nil, List.append_nil] using a16
  · rintro ⟨plan, E, s, xs, ys, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩
    refine ⟨plan, E, s, xs, ys, a1, a2, a3, a4, a5, a6, nofun, a7, a8, a9, a10, a11, a12, a13, a14, ?_, ?_, a17, nofun⟩
    · simpa only [constantAreas, List.map_nil, List.append_nil] using a15
    · simpa only [constantAreas, List.map_nil, List.append_nil] using a16

/-- Without a premise and without constants it is exactly `Certified`, for every load address that the claim allows. -/
theorem certifiedWith_nil (placed : Placed base) :
    CertifiedWith [] base [] f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value ↔
      Certified f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value :=
  ⟨fun h => ⟨h.sound, h.aligned, h.bounded, h.named, h.told, h.shiftsTold, satisfiableWith_nil.1 h.satisfiable, worksWith_nil.1 h.works⟩,
   fun h => ⟨h.sound, placed, rfl, rfl, nofun, List.nodup_nil, nofun, rfl, rfl, nofun, nofun, h.aligned, rfl, h.bounded, h.named, h.told, h.shiftsTold, satisfiableWith_nil.2 h.satisfiable, worksWith_nil.2 h.works⟩⟩

theorem fileData_append {s : State} {a b : List Constant} : FileData s base (a ++ b) ↔ FileData s base a ∧ FileData s base b :=
  ⟨fun h => ⟨fun c m => h c (List.mem_append_left _ m), fun c m => h c (List.mem_append_right _ m)⟩,
   fun h c m => (List.mem_append.1 m).elim (h.1 c) (h.2 c)⟩

/-! ## A file that Linux loads at any address -/
/-- Where a constant stands, without a wrap-around. -/
theorem Constant.start_toNat {c : Constant} (fine : c.fine = true) (low : base.toNat < 2^54) : (c.start base).toNat = base.toNat + c.at_ := by
  simp only [Constant.fine, Bool.and_eq_true, decide_eq_true_eq] at fine
  simp only [Constant.start, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The two numbers in `FileData` hold by themselves. So the only premise about the memory is that the bytes stand there and can be read. -/
theorem fileData_moved {s : State} (sound : constantsSound data = true) (low : base.toNat < 2^54)
    (there : ∀ c ∈ data, Access.ReadGrant s (c.start base) c.bytes.length ∧ StoreLoop.Words (memory s) (c.start base) 1 c.bytes) :
    FileData s base data := by
  intro c m
  have fine : c.fine = true := by
    simp only [constantsSound, Bool.and_eq_true, List.all_eq_true] at sound
    exact sound.1 c m
  have at_ := Constant.start_toNat fine low
  have f := fine
  simp only [Constant.fine, Bool.and_eq_true, decide_eq_true_eq] at f
  refine ⟨fun z => ?_, by omega, there c m⟩
  rw [z] at at_
  simp at at_
  omega

/-- What is computed from the file alone, with distances from the load address: (distance, number of instructions) for each code. -/
def outsideInFile (data : List Constant) (codes : List (Nat × Nat)) : Bool := data.all fun c => codes.all fun f =>
  decide (c.at_ + c.bytes.length ≤ f.1) || decide (f.1 + 4 * f.2 ≤ c.at_)

/-- It is enough for every load address. -/
theorem outside_moved {fs : List Code} {codes : List (Nat × Nat)} (sound : constantsSound data = true) (low : base.toNat < 2^54)
    (where_ : ∀ f ∈ fs, ∃ p ∈ codes, (Layout.pc f.pc f.text 0).toNat = base.toNat + p.1 ∧ f.text.count = p.2)
    (ok : outsideInFile data codes = true) : OutsideCode base data fs := by
  intro c m f n
  obtain ⟨p, hp, start, count⟩ := where_ f n
  have fine : c.fine = true := by
    simp only [constantsSound, Bool.and_eq_true, List.all_eq_true] at sound
    exact sound.1 c m
  have at_ := Constant.start_toNat fine low
  simp only [outsideInFile, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  have := ok c m p hp
  rw [at_, start, count]
  omega
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
