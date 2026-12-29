# SPDX-License-Identifier: Apache-2.0
"""Fixed arrays in a struct. In the model the field is a list, with its length proved in the struct."""

HELPERS = """def fieldVector {α : Type} (xs : List α) {n : Nat} (h : xs.length = n) : Vector α n :=
  ⟨xs.toArray, by simpa using h⟩

theorem fieldVector_back {α : Type} {n : Nat} (xs : Vector α n) :
    fieldVector xs.toList (n := n) (by simp) = xs := by
  apply Vector.ext
  intro i hi
  simp [fieldVector]

theorem fieldVector_get {w n : Nat} (xs : List (BitVec w)) (h : xs.length = n) (i : Nat) (hi : i < n) :
    (fieldVector xs h)[i] = xs.getD i 0 := by
  simp [fieldVector, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < xs.length by omega)]

theorem fieldVector_set {α : Type} {n : Nat} (xs : List α) (h : xs.length = n) (i : Nat) (hi : i < n) (v : α) :
    fieldVector (xs.set i v) (n := n) (by simp [h]) = (fieldVector xs h).set i v hi := by
  apply Vector.ext
  intro j hj
  simp [fieldVector, List.getElem_set]

theorem fieldShift (x : BitVec 64) (k : Nat) :
    x <<< k = BitVec.ofNat 64 (2^k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]"""


def rule(w, t, index, field, width, offset):
    from .memory import name
    n, f, count = t.name, name(field), t.struct.counts[field]
    k, obj = w.at[n], f"m.{n}"
    use = ".inr" if t.writes else ".inl"
    head = (f"{n}_{field} (call : Call E s m0) (now : {w.here()}) {{p : BitVec 64}} {{i : Nat}}\n"
            f"    (at_ : p = {n}Block.base s + BitVec.ofNat 64 ({offset} + {width} * i)) (hi : i < {count})")
    span = f"SpanAt (InAreas (touched s m0)) p {width} {width}"
    fit = f"(by change {offset} + {width} * i + {width} ≤ {t.struct.size}; omega)"
    al = f"(by omega : ({offset} + {width} * i) % {width} = 0)"
    w.put(f"""theorem load_{head} :
    {span} ∧ ReadOK s V p {width} ({obj}.{f}.getD i 0) := by
  refine now.loadField call.{n}_given ({use} rfl) (List.mem_of_getElem? (i := {k}) rfl) at_
    {fit} (by decide) {al} ?_
  intro q
  rw [← fieldVector_get _ {obj}.{field}_count i hi]
  exact q{'.2'*index}.1 i hi""")
    if not t.writes:
        return
    change = f"{f} := {obj}.{f}.set i v, {field}_count := by simp [{obj}.{field}_count]"
    post = w.here(mem=w.update(t, change), v=f"(patch V p {width} (fun j => d.extractLsb' (8 * j) 8))")
    updated = "trivial"
    for g, _, _ in reversed(t.struct.fields):
        step = "Updated.element hi" if g == field else "Updated.miss (by omega)"
        updated = f"({step} {updated})"
    w.put(f"""theorem store_{head}
    {{d v : BitVec ({width} * 8)}} (data : d = v) : {span} ∧ WriteNormalOK E s p {width} ∧
      {post} := by
  refine now.storeField (y' := {w.cells(t)} {{ {obj} with {change} }}) call.{n}_given rfl (i := {k}) rfl at_ data
    {fit} (by decide) {al} (by decide) (by decide) ?_ ?_
  · intro _
    apply List.all_eq_true.mpr
    intro j hj
    have hj' : j < {width} := List.mem_range.mp hj
    apply List.any_eq_true.mpr
    refine ⟨⟨{offset}, {width}, {count}, []⟩, List.mem_of_getElem? (i := {index}) rfl, decide_eq_true ?_⟩
    change {offset} ≤ {offset} + {width} * i + j ∧ {offset} + {width} * i + j < {offset} + {width} * {count}
    omega
  · simp only [{n}Cells, fieldVector_set _ {obj}.{field}_count i hi]
    exact {updated}""")
