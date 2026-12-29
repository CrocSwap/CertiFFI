/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryValues
public import CertiFFI.Card.Entry.CallSafety.MemoryConstants
public import CertiFFI.Card.Entry.CallSafety.WorksVarsRules
public import CertiFFI.Card.Entry.CallSafety.TransferOps

/-! Variables of the program among the objects of a function's memory (MemoryValues.lean):
at a fixed distance from the load address `base`. These are rules for proofs of `WorksVars`;
that the bytes stand there is its premise `VariablesGiven`. A variable is a `Block`
(`Variable.block`) or, for an array variable, an `ArrayArg` (`Variable.array`), so `blockObj`,
`arrayObj`, `Now.loadField`, `Now.storeField`, `Now.loadItem`, `Now.storeItem` and `Now.block`
serve for variables as they are. -/
@[expose] public noncomputable section
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
variable {E : Env} {s : State} {V : Bytes} {T : List Area} {os : List Obj} {base : BitVec 64}

/-! ## 1. A variable as a `Block` object -/
theorem Variable.use_readable (v : Variable) : v.use = .read ∨ v.use = .update := by
  cases h : v.written <;> simp [Variable.use, h]

/-- A scalar or struct variable as an object, via `Variable.block`. -/
abbrev varObj (s : State) (base : BitVec 64) (al : Nat) (v : Variable)
    (inside : Inside v.size v.parts) (y : Contents v.parts) : Obj :=
  blockObj s (v.block s base al) inside y

theorem varObj_area (s : State) (base : BitVec 64) (al : Nat) (v : Variable)
    (inside : Inside v.size v.parts) (y : Contents v.parts) :
    (varObj s base al v inside y).area = ⟨v.written, v.start base, v.size⟩ :=
  (blockObj_area s (v.block s base al) inside y).trans (v.block_area s base al)

theorem varObj_low {al : Nat} {v : Variable} {inside : Inside v.size v.parts}
    {x y : Contents v.parts} (g : BlockGiven (v.block s base al) E s x) :
    (varObj s base al v inside y).area.size = 0 ∨
      (varObj s base al v inside y).area.start.toNat + (varObj s base al v inside y).area.size ≤ 2^55 :=
  .inr g.low

theorem varObj_start {al : Nat} {v : Variable} {inside : Inside v.size v.parts}
    {x : Contents v.parts} (g : BlockGiven (v.block s base al) E s x) :
    (varObj s base al v inside x).holds (memory s) :=
  BlockHolds.start g v.use_readable

/-- A written variable at the return, in the words of `VariablesAfter`. -/
theorem Now.variable {al : Nat} {v : Variable} {inside : Inside v.size v.parts} {y : Contents v.parts}
    (now : Now s T os V) (mem : varObj s base al v inside y ∈ os) (free : ∀ p ∈ v.parts, p.valid = []) :
    Holds V (v.start base) v.parts y ∧
      ∀ j < v.size, ¬ inPart v.parts j →
        V (v.start base + BitVec.ofNat 64 j) = memory s (v.start base + BitVec.ofNat 64 j) :=
  (now.block mem free).variable

theorem var_at (s : State) (base : BitVec 64) (al : Nat) (v : Variable) (off : Nat) :
    v.start base + BitVec.ofNat 64 off = (v.block s base al).base s + BitVec.ofNat 64 off := by
  rw [Variable.block_base]

theorem var_at_zero (s : State) (base : BitVec 64) (al : Nat) (v : Variable) :
    v.start base = (v.block s base al).base s + BitVec.ofNat 64 0 := by
  rw [Variable.block_base, BitVec.add_zero]

/-! ## 2. An array variable as an `ArrayArg` object -/
/-- An array variable with `count` elements of `elemSize` bytes as an `ArrayArg` for one call `s`. -/
abbrev Variable.array (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable) : ArrayArg :=
  ⟨elemSize, .belowSP (s.regs.SP_EL0 - v.start base).toNat, .fixed count, v.use⟩

theorem Variable.array_address (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable) :
    (v.array s base elemSize count).place.address s = v.start base :=
  v.block_base s base 1

theorem Variable.array_itemAt_zero (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable) :
    v.start base = itemAt s (v.array s base elemSize count) 0 := by
  rw [← v.array_address s base elemSize count, itemAt_zero]

theorem Variable.array_area (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable)
    (hsz : v.size = elemSize * count) :
    (⟨(v.array s base elemSize count).use.writes, (v.array s base elemSize count).place.address s,
      (v.array s base elemSize count).size * count⟩ : Area) = ⟨v.written, v.start base, v.size⟩ := by
  rw [Variable.array_address, hsz]
  show (⟨v.use.writes, v.start base, elemSize * count⟩ : Area) = _
  cases e : v.written <;> simp only [Variable.use, e] <;> rfl

/-- An array variable as an `Obj`, via `arrayObj`. -/
abbrev varArrayObj (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable)
    (n : Nat) (ys : List (BitVec (elemSize * 8))) : Obj :=
  arrayObj s (v.array s base elemSize count) n ys

theorem varArrayObj_area (s : State) (base : BitVec 64) (elemSize count : Nat) (v : Variable)
    {n : Nat} (hsz : v.size = elemSize * count) (hn : n = count) (ys : List (BitVec (elemSize * 8))) :
    (varArrayObj s base elemSize count v n ys).area = ⟨v.written, v.start base, v.size⟩ := by
  rw [hn]
  exact v.array_area s base elemSize count hsz

/-- Turn `VariableGiven` for a single-part array variable into `ArrayGiven` on `x.toList`. -/
theorem VariableGiven.array {name : String} {at_ size elemSize count : Nat} {written : Bool}
    {x : Vector (BitVec (elemSize * 8)) count}
    (h : VariableGiven base ⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ E s (x, ()))
    (hsz : size = elemSize * count)
    (unit : ((⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ : Variable).start base).toNat % elemSize = 0) :
    ArrayGiven ((⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ : Variable).array s base elemSize count) E s x.toList := by
  let v : Variable := ⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩
  have hlen : x.toList.length = count := Vector.length_toList
  have hlow : (v.start base).toNat + size ≤ 2^55 := by
    rw [Variable.start_toNat h.low]; exact h.low
  constructor
  · exact hlen
  · rw [Variable.array_address]
    show (v.start base).toNat + elemSize * x.toList.length ≤ 2^55
    rw [hlen, ← hsz]; exact hlow
  · rw [Variable.array_address]; exact unit
  · intro _
    rw [Variable.array_address]
    show Access.ReadGrant s (v.start base) (elemSize * x.toList.length) ∧
      StoreLoop.Words (memory s) (v.start base) elemSize x.toList
    rw [hlen, ← hsz]
    refine ⟨h.read.1, fun i hi => ?_⟩
    have hi' : i < count := hlen ▸ hi
    have hget : x.toList[i]?.getD 0 = x[i]'hi' := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some, Vector.getElem_toList]
    rw [hget]
    simpa only [Nat.zero_add] using h.read.2.1 i hi'
  · intro w
    rw [Variable.array_address]
    show Access.WriteGrant E s (v.start base) (elemSize * x.toList.length)
    rw [hlen, ← hsz]
    refine h.write ?_
    cases e : written with
    | true => rfl
    | false => exact absurd (by show v.use = .read; simp [v, Variable.use, e]) w

theorem varArrayObj_low {elemSize count : Nat} {v : Variable}
    {xs ys : List (BitVec (elemSize * 8))}
    (g : ArrayGiven (v.array s base elemSize count) E s xs) :
    (varArrayObj s base elemSize count v xs.length ys).area.size = 0 ∨
      (varArrayObj s base elemSize count v xs.length ys).area.start.toNat +
        (varArrayObj s base elemSize count v xs.length ys).area.size ≤ 2^55 :=
  .inr g.low

theorem varArrayObj_start {elemSize count : Nat} {v : Variable}
    {xs : List (BitVec (elemSize * 8))}
    (g : ArrayGiven (v.array s base elemSize count) E s xs) :
    (varArrayObj s base elemSize count v xs.length xs).holds (memory s) :=
  ArrayHolds.start g v.use_readable

/-- Turn a `List` of elements back into a `Vector` of fixed length `count`, for `After`. -/
def toVector {w : Nat} (count : Nat) (ys : List (BitVec w)) : Vector (BitVec w) count :=
  Vector.ofFn fun i : Fin count => ys[i.val]?.getD 0

theorem toVector_toList {w : Nat} {count : Nat} {ys : List (BitVec w)} (h : ys.length = count) :
    (toVector count ys).toList = ys := by
  apply List.ext_getElem (by simp [toVector, h])
  intro i hi1 hi2
  simp [toVector, List.getElem?_eq_getElem hi2]

/-- A written array variable at the return, in the words of `VariablesAfter`. -/
theorem Now.variableArray {name : String} {at_ size elemSize count : Nat} {written : Bool}
    {n : Nat} {ys : List (BitVec (elemSize * 8))}
    (now : Now s T os V)
    (mem : varArrayObj s base elemSize count ⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ n ys ∈ os)
    (hn : n = count) (hsz : size = elemSize * count) :
    Holds V ((⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ : Variable).start base)
      [⟨0, elemSize, count, []⟩] (toVector count ys, ()) ∧
      ∀ j < size, ¬ inPart [⟨0, elemSize, count, []⟩] j →
        V ((⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ : Variable).start base + BitVec.ofNat 64 j) =
          memory s ((⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩ : Variable).start base + BitVec.ofNat 64 j) := by
  let v : Variable := ⟨name, at_, size, [⟨0, elemSize, count, []⟩], written⟩
  have h : ArrayHolds s (v.array s base elemSize count) V n ys := now.holds _ mem
  have hlen : ys.length = count := h.length.trans hn
  refine ⟨⟨fun i hi => ?_, trivial⟩, fun j hj hnot => False.elim (hnot ⟨⟨0, elemSize, count, []⟩, List.mem_cons_self, by dsimp; omega, by dsimp; omega⟩)⟩
  have hw := h.words i (hlen.symm ▸ hi)
  rw [Variable.array_address] at hw
  simpa only [toVector, Vector.getElem_ofFn, Nat.zero_add] using hw

/-! ## 3. Argument registers (`Args`) -/
theorem argsOf_setWidth (s : State) (r : Fin 8) {w : Nat} (h : w ≤ 64) :
    (argsOf s r).setWidth w = Claim.arg w s r.val := by
  rw [argsOf, arg_64 s r.val (by omega), arg_low s r.val (by omega) h]

theorem argsOf_val (s : State) (r : Fin 8) :
    argsOf s r = s.regs.gpr[r.val]'(by omega) :=
  arg_64 s r.val (by omega)

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
