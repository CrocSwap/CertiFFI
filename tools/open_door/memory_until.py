# SPDX-License-Identifier: Apache-2.0
"""Read-only arrays ending at the first zero. Length tuples are ("until", name, register)."""
import re


def argument(what, name, identifier, stop):
    match = re.fullmatch(rf"(ro)Array (U8|U16|U32|U64) @ (x[0-7]) until 0(?: max ({identifier}))?", what)
    if not match:
        stop(f"{name}: `{what}` is not supported. Use `roArray U8 @ x0 until 0` with optional `max n`. "
             "Only unsigned elements, a register address and the end mark 0 are supported, without `or null`")
    return match


def resolve(t, numbers, signs, stop):
    nm = t.length[1]
    reg = None
    if nm:
        reg = next((r for n, b, r in numbers if n == nm and b == 64 and not signs[n]), None)
        if reg is None:
            stop(f"{t.name}: `max {nm}` needs a U64 argument. The limit counts all 64 bits of the register")
    t.length = ("until", nm, reg)


def present(arrays):
    return any(t.length[0] == "until" for t in arrays)


def combinations(arrays, structs, indexed, tail, stop):
    if present(arrays):
        for flag, what in [(indexed, "a table read by an index"), (tail[5] or tail[6], "calls or assumes"),
                           (tail[7], "constant tables"), (tail[8], "variables"), (tail[4], "own stack arrays (stack)"),
                           (any(t.null for t in structs), "or null"), (any(t.incoming for t in structs), "arguments at sp")]:
            if flag:
                stop(f"`until` together with {what} is not supported")


def instructions(report, stop):
    from tools.open_door.vectors import PREFIX
    if report["calls"]:
        stop("`until` in a function with calls is not supported")
    for row in report["instructions"]:
        if (row["op"] or "").startswith(PREFIX):
            stop(f"instruction {row['index']}: `until` with vector registers is not supported")


def length(t):
    r = t.length[2]
    return ".upTo [(0, 0)] " + ("none" if r is None else f"(some (.reg {r}))")


# k is the number of nonzero elements. If there is no last element the limit was reached.
FACTS = """private theorem zeroEnd {w : Nat} {xs : List (BitVec w)} {lim : Option Nat}
    (h : ∃ before last, xs = before ++ last.toList ∧ EndsAt [(0, 0)] lim before last) :
    ∃ k, (xs.length = k ∧ lim = some k ∨ xs.length = k + 1 ∧ ∀ n, lim = some n → k < n) ∧
      ∀ i : Nat, xs[i]?.getD 0 ≠ 0 ↔ i < k := by
  obtain ⟨ys, last, rfl, nonzero, ends⟩ := h
  refine ⟨ys.length, ?_, ?_⟩
  · cases last <;> cases lim <;> simp_all [Option.toList]
  · intro i
    by_cases hi : i < ys.length
    · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      have nz := nonzero ys[i] (List.getElem_mem hi)
      simp [Ranges.has] at nz
      simp [hi]
      exact fun eq => nz (by rw [eq]; rfl)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)]
      cases last with
      | none => simp [hi]
      | some z =>
        have hz : z = 0 := by
          apply BitVec.eq_of_toNat_eq
          cases lim <;> simp [Ranges.has] at ends ⊢ <;> omega
        cases i - ys.length <;> simp [hi, hz]"""


def rules(t):
    n, r = t.name, t.length[2]
    xs = f"m0.{n}"
    cap = f"s.regs.gpr[{r}].toNat"
    lim = "none" if r is None else f"(some {cap})"
    first = "" if r is None else f" (room : 0 < {cap})"
    more = "" if r is None else f" (room : i + 1 < {cap})"
    head = f"theorem Call.{n}_"
    call = " (call : Call E s m0)"
    return f"""{head}ends{call} :
    ∃ before last, {xs} = before ++ last.toList ∧ EndsAt [(0, 0)] {lim} before last :=
  call.{n}_given.count
{head}first{call}{first} : 0 < {xs}.length := by
  obtain ⟨k, h, _⟩ := zeroEnd call.{n}_ends
  simp at h
  omega
{head}next{call} {{i : Nat}} (hi : i < {xs}.length) (nz : {xs}[i] ≠ 0){more} :
    i + 1 < {xs}.length := by
  obtain ⟨k, h, at_⟩ := zeroEnd call.{n}_ends
  have := (at_ i).mp (by simpa [List.getElem?_eq_getElem hi] using nz)
  simp at h
  omega
{head}last{call} {{i : Nat}} (hi : i < {xs}.length) (z : {xs}[i] = 0) :
    i + 1 = {xs}.length := by
  obtain ⟨k, h, at_⟩ := zeroEnd call.{n}_ends
  have : ¬ i < k := fun lt => (at_ i).mpr lt (by simp [List.getElem?_eq_getElem hi, z])
  omega
{head}before{call} {{i : Nat}} (hi : i + 1 < {xs}.length) : {xs}[i] ≠ 0 := by
  obtain ⟨k, h, at_⟩ := zeroEnd call.{n}_ends
  simpa [List.getElem?_eq_getElem (show i < {xs}.length by omega)] using (at_ i).mpr (by omega)""" + ("" if r is None else f"""
{head}bound{call} : {xs}.length ≤ {cap} := by
  obtain ⟨k, h, _⟩ := zeroEnd call.{n}_ends
  simp at h
  omega""")


def example_count(t, items):
    r = t.length[2]
    before = items if items[-1] else items[:-1]
    last = "none" if items[-1] else "some 0"
    values = ", ".join(str(x) for x in before)
    proof = "" if r is None else f"show EndsAt _ (some (arg 64 start {r}).toNat) _ _; rw [number{r}]; "
    return f"⟨[{values}], {last}, rfl, by {proof}simp [EndsAt, Ranges.has]⟩"
