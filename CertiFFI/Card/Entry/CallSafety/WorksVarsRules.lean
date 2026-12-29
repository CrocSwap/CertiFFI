/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVars
public import CertiFFI.Card.Entry.CallSafety.WorksWithRules
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! `WorksVars` against `WorksWith` and `WorksSigned`, and a variable as a `Block`. Not trusted: the kernel checks it. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {base : BitVec 64} {data : List Constant} {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
  {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
  {allowed : Args → Ins blocks → Rows arrays → Before [] → Prop} {stack : Args → Ins blocks → Rows arrays → Before [] → Nat}
  {steps : Option (Args → Ins blocks → Rows arrays → Before [] → Nat)}
  {value : Args → Ins blocks → Rows arrays → Before [] → answer.Value × Outs blocks × Results arrays × After []}

/-- Without variables it is `WorksWith` without assumed functions. -/
theorem worksVars_nil : WorksVars false base data [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value ↔
    WorksWith [] base data f reaches blocks arrays inputs meet free18 kept answer results (fun s xs ys => allowed (argsOf s) xs ys ())
      (fun s xs ys => stack (argsOf s) xs ys ()) (steps.map fun k s xs ys => k (argsOf s) xs ys ())
      (fun s xs ys => let o := value (argsOf s) xs ys (); (o.1, o.2.1, o.2.2.1)) := by
  constructor
  · intro h plan E s a b c d _ files i xs hx ys hy al
    have h := h plan E s a b c d nofun files i xs hx ys hy () trivial al
    simpa only [variableAreas, List.map_nil, List.append_nil, VariablesAfter, and_true, EndedLibrary, Option.map_map, Function.comp_def] using h
  · intro h plan E s a b c d _ files i xs hx ys hy ⟨⟩ _ al
    have h := h plan E s a b c d nofun files i xs hx ys hy al
    simpa only [variableAreas, List.map_nil, List.append_nil, VariablesAfter, and_true, EndedLibrary, Option.map_map, Function.comp_def] using h

/-- And for a function that signs its return address, without tables, it is `WorksSigned`. -/
theorem worksVars_signed_nil : WorksVars true base [] [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value ↔
    WorksSigned f reaches blocks arrays inputs meet free18 kept answer results (fun s xs ys => allowed (argsOf s) xs ys ())
      (fun s xs ys => stack (argsOf s) xs ys ()) (steps.map fun k s xs ys => k (argsOf s) xs ys ())
      (fun s xs ys => let o := value (argsOf s) xs ys (); (o.1, o.2.1, o.2.2.1)) := by
  constructor
  · intro h plan E s a b c d signs i xs hx ys hy al
    have h := h plan E s a b c d (fun _ => signs) nofun i xs hx ys hy () trivial al
    simpa only [variableAreas, constantAreas, List.map_nil, List.append_nil, VariablesAfter, and_true, Option.map_map, Function.comp_def] using h
  · intro h plan E s a b c d signs _ i xs hx ys hy ⟨⟩ _ al
    have h := h plan E s a b c d (signs rfl) i xs hx ys hy al
    simpa only [variableAreas, constantAreas, List.map_nil, List.append_nil, VariablesAfter, and_true, Option.map_map, Function.comp_def] using h

/-! ## In the rules a variable is a `Block`
For one call every address is some number of bytes below the stack pointer. So each variable is a block with such a place, and all rules for blocks serve for it. The claim
itself doesn't use this. `al`: the alignment that the loads and stores need, at most that of the address. -/
def Variable.block (s : State) (base : BitVec 64) (al : Nat) (v : Variable) : Block :=
  ⟨.belowSP (s.regs.SP_EL0 - v.start base).toNat, v.size, al, v.parts, v.use, false, false⟩
theorem Variable.block_base (s : State) (base : BitVec 64) (al : Nat) (v : Variable) : (v.block s base al).base s = v.start base := by
  show s.regs.SP_EL0 - BitVec.ofNat 64 (s.regs.SP_EL0 - v.start base).toNat = v.start base
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize s.regs.SP_EL0 = p, v.start base = q
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub]
  have := p.isLt
  have := q.isLt
  omega
theorem Variable.start_toNat {base : BitVec 64} {v : Variable} (low : base.toNat + v.at_ + v.size ≤ 2^55) : (v.start base).toNat = base.toNat + v.at_ := by
  rw [Variable.start, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.at_ < 2^64), Nat.mod_eq_of_lt (by omega)]
variable {E : Env} {s : State} {v : Variable} {V : Bytes}
theorem VariableGiven.block {x : Contents v.parts} (h : VariableGiven base v E s x) {al : Nat} (unit : (v.start base).toNat % al = 0)
    (free : ∀ p ∈ v.parts, p.valid = []) : BlockGiven (v.block s base al) E s x := by
  have low : (v.start base).toNat + v.size ≤ 2^55 := by rw [Variable.start_toNat h.low]; exact h.low
  constructor
  · rw [Variable.block_base]; exact h.some
  · rw [Variable.block_base]; exact low
  · rw [Variable.block_base]; exact unit
  · rw [Variable.block_base]; exact fun _ => ⟨h.read.1, h.read.2, valid_free _ free _⟩
  · rw [Variable.block_base]
    intro w
    refine h.write ?_
    cases e : v.written with
    | true => rfl
    | false => exact absurd (by show v.use = .read; rw [Variable.use, e]) w
/-- The area is the one of the claim. -/
theorem Variable.block_area (s : State) (base : BitVec 64) (al : Nat) (v : Variable) :
    (⟨(v.block s base al).use.writes, (v.block s base al).base s, (v.block s base al).size⟩ : Area) = ⟨v.written, v.start base, v.size⟩ := by
  rw [Variable.block_base]
  show (⟨v.use.writes, v.start base, v.size⟩ : Area) = _
  cases e : v.written <;> simp only [Variable.use, e] <;> rfl
/-- What the claim says at the end about a variable that is written. -/
theorem WrittenBlock.variable {al : Nat} {y : Contents v.parts} (h : WrittenBlock s (v.block s base al) V y) :
    Holds V (v.start base) v.parts y ∧ ∀ j < v.size, ¬ inPart v.parts j → V (v.start base + BitVec.ofNat 64 j) = memory s (v.start base + BitVec.ofNat 64 j) := by
  have e := Variable.block_base s base al v
  have a := h.1
  have c := h.2.2 rfl
  rw [e] at a c
  exact ⟨a, c⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
