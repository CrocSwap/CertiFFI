# SPDX-License-Identifier: Apache-2.0
"""Propose structural bounds. Lean must check entry and every successor."""
import re

from .value_trace import SIGNED_FORM, SIGNED_LT, signed, var, lit


def parts(x):
    yield x
    if x.op not in ("lit", "var"):
        for arg in x.args:
            yield from parts(arg)


def unbounded_sums(em, bounds):
    """The pairs (lo, hi) of carried values that are added where nothing says anything about lo.

    The range goal of such a sum is false for a large lo, so without a further bound the function
    cannot pass. A wrong guess here costs nothing. Only pairs with a test lo < hi in the loop count.
    """
    values = [var(label) for label in em.abi.values]
    tests = {t.predicate.args for s in em.plan.body for t in s.tests if t.taken and t.predicate.op == "<"}
    pairs = []
    for s in em.plan.body:
        words = em.program.paths[s.index].words
        for word, _, x in s.writes:
            if x.op != "+" or not all(y in values for y in x.args):
                continue
            known = [y for t in s.tests if words.index(t.word) < words.index(word) for y in parts(t.predicate)]
            for lo, hi in (x.args, x.args[::-1]):
                name = rf"\bv{values.index(lo)}\b"
                if (lo != hi and lo not in known and (lo, hi) in tests
                        and not any(re.search(name, bound) for bound in bounds) and (lo, hi) not in pairs):
                    pairs.append((lo, hi))
    return pairs


def candidates(em):
    """Use initial extents and nonnegative differences, independently of the model.

    A bypass with a nonzero input and an equivalent latch can strengthen
    the head condition. If this guess is wrong the closure proof fails.
    """
    plan = em.plan
    initial = [plan.entry.get(r) for r in em.program.skeleton.carried]
    values = [var(label) for label in em.abi.values]
    terms = {sub for s in plan.body for _, _, x in s.writes for sub in parts(x)}
    arrays = {var(label + ".length") for label, _, _, n in em.abi.arguments if n is not None}
    positive = {t.predicate.args[0] for t in plan.entry.tests if not t.taken
                and t.predicate.op == "=" and t.predicate.args[1] == lit(0)}
    bounds = []
    # A bottom test that continues while the next index differs from the length
    # keeps the index strictly inside, given a guard against the empty array.
    carried = em.program.skeleton.carried
    for s in plan.body:
        if em.program.paths[s.index].returns:
            continue
        for t in s.tests:
            for limit, following in (t.predicate.args[:2], t.predicate.args[1::-1]):
                if (t.predicate.op == "=" and not t.taken and limit in arrays and following.op == "+"
                        and following.args[0] in values and following.args[1] == lit(1)
                        and s.get(carried[values.index(following.args[0])]) == following):
                    inside = f"v{values.index(following.args[0])} < {em.term(limit)}"
                    if inside not in bounds:
                        bounds.append(inside)
    # A signed test against the length says nothing about an index above 2^63.
    # An index from zero that passes it stays at or below the length.
    for s in plan.body:
        for t in s.tests:
            p = t.predicate
            if (p.op == SIGNED_LT and p.args[0] in values and p.args[1] in arrays
                    and initial[values.index(p.args[0])] == lit(0)):
                below = f"v{values.index(p.args[0])} ≤ {em.term(p.args[1])}"
                if below not in bounds and below.replace("≤", "<") not in bounds:
                    bounds.append(below)
    for i, (v, init) in enumerate(zip(values, initial, strict=True)):
        if init in arrays:
            bounds.append(f"v{i} ≤ {em.term(init)}")
        diffs = [x.args[1] for x in terms if x.op == "-" and x.args[0] == v and x.args[1] in values]
        for lo in sorted(diffs, key=values.index):
            j = values.index(lo)
            strict = init in positive and initial[j] == lit(0)
            bounds.append(f"v{j} {'<' if strict else '≤'} v{i}")
        if init in positive and not diffs:
            bounds.append(f"0 < v{i}")
        # A strictly shrinking quantity can pay for a unit increment.
        if any(x.op == "/" and x.args[0] == v for x in terms):
            for j, other in enumerate(values):
                if initial[j] == lit(0) and any(x.op == "+" and x.args == (other, lit(1))
                                                 for x in terms):
                    bounds.append(f"v{i} + v{j} ≤ {em.term(init)}")
    # A sum of both ends may be computed before the test lo < hi.
    for lo, hi in unbounded_sums(em, bounds):
        i, j = values.index(hi), values.index(lo)
        if initial[i] in arrays and initial[j] == lit(0):
            bounds.append(f"v{j} ≤ v{i}")
    # A value that goes down by one in every round pays for a counter that goes up by one. This is only for a counter
    # that no test and no other bound mentions: its range goal is false without a bound, so no proof is lost.
    rounds = [s for s in plan.body if not em.program.paths[s.index].returns]
    tested = {y for s in plan.body for t in s.tests for y in parts(t.predicate)}
    for j, up in enumerate(values):
        if initial[j] != lit(0) or up in tested or any(re.search(rf"\bv{j}\b", bound) for bound in bounds):
            continue
        for i, down in enumerate(values):
            if (rounds and initial[i].op == "var" and all(
                    (x := s.get(carried[i])).op == "-" and x.args == (down, lit(1))
                    and (y := s.get(carried[j])).op == "+" and y.args == (up, lit(1)) for s in rounds)):
                bounds.append(f"v{i} + v{j} ≤ {em.term(initial[i])}")
                break
    return bounds


def emit(em):
    binders = " ".join(f"({n} : {t})" for n, t in em.inputs)
    args = " ".join(n for n, _ in em.inputs)
    ns = [f"v{i}" for i in range(len(em.abi.values))]
    pat = "(" + ", ".join(ns) + ")"
    unpack = ("  rcases v with ⟨" + ", ".join(ns) + "⟩\n") if len(ns) > 1 else ""
    bounds = " ∧ ".join(candidates(em)) or "True"
    # With one carried value the facts have type Values. omega reads them at type Nat.
    facts = f"Values, {SIGNED_FORM}" if signed(em.plan) else "Values"
    def checked(h):
        return f"""  simp only [{h}, bound] at *
  repeat' split at e
  all_goals cases e <;> (try dsimp only) <;> (try simp only [{facts}] at *) <;> omega"""
    return f"""
def bound {binders} (v : Values) : Prop :=
  let {pat} := v
  {bounds}

theorem entryBound {binders} (w : Values) (e : (start {args}).1 = .inr w) :
    bound {args} w := by
{checked('start')}

theorem stepBound {binders} (v w : Values) (h : bound {args} v)
    (e : (visit {args} v).1 = .inr w) : bound {args} w := by
{unpack}{checked('visit')}
"""


def safety(em):
    """Generate range goals *at the write*, before any later test can help.
    In particular an array access cannot justify itself by its loaded value.
    """
    ns = [f"v{i}" for i in range(len(em.abi.values))]
    pat = "(" + ", ".join(ns) + ")"
    binders = " ".join(f"({n} : {t})" for n, t in em.inputs)
    values = " ".join(ns)
    args = " ".join(n for n, _ in em.inputs)
    result = []
    facts = f"Values, {SIGNED_FORM}" if signed(em.plan) else "Values"
    seen = set()
    for s in em.plan.body:
        path = em.program.paths[s.index]
        for word, _, x in s.writes:
            if x.op not in ("read", "+", "-", "/", "if"):
                continue
            earlier = tuple(t for t in s.tests if path.words.index(t.word) < path.words.index(word))
            if (word, x, earlier) in seen:
                continue
            seen.add((word, x, earlier))
            premises = " ".join(f"(g{t.word} : {'' if t.taken else '¬'}{em.term(t.predicate)})"
                                for t in earlier)
            if x.op == "read":
                base, ix = x.args
                goal = f"{em.term(ix)} < {em.term(base)}.length"
            elif x.op == "-":
                goal = f"{em.term(x.args[1])} ≤ {em.term(x.args[0])}"
            else:
                goal = f"{em.term(x)} < 2^64"
            extents = " ".join(f"(size{i} : {n}.length ≤ 2^55)" for i, (n, ty) in enumerate(em.inputs)
                               if ty.startswith("List "))
            result.append(f"""theorem range{word}_{len(result)} {binders} ({values} : Nat)
    {extents} (h : bound {args} {pat}) {premises} :
    {goal} := by
  simp only [bound] at h
  repeat' split
  all_goals ((try simp only [{facts}] at *) <;> omega)""")
    return "\n\n".join(result)
