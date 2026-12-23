# SPDX-License-Identifier: Apache-2.0
"""Append a checked loop branch to a live straight-line segment.

Import CallSafety.LoopBranch and LoopControl. The block supplies t, cur,
snap at its last instruction. Each fragment binds v, edge, after, moved
and event for the recorded one-step transfer.
"""
from .assembly import _term
from .loop import LoopGap


def _edge(rows, word, target, taken, *, guard, placed, scope, good, det):
    if type(taken) is not bool:
        raise ValueError("expected concrete branch direction")
    row = rows[word]
    if row.targets != (target, word+1) or row.tag != ("cbz" if guard else "condBranch"):
        raise LoopGap(word, "stale branch", "contradiction")
    fields = "⟨" + ", ".join(map(str, row.fields)) + "⟩"
    method = "guardStep" if guard else "latch"
    flags = "" if guard else "rfl "
    return (f"  obtain ⟨v,edge,after,moved,event⟩ := Loop.{method} (P := {_term(scope)}) "
            f"(t := t) {_term(placed)} {_term(good)} {_term(det)}\n"
            f"    {word} {target} {fields} {str(taken).lower()} rfl (by decide +kernel) "
            f"cur snap {flags}branchTest\n")


def emit_guard(rows, loop, *, taken, count, counter, bound, placed="placement",
               scope="P", good="good", det="det"):
    """counter binds the CBZ operand to count before any counter copy.
    bound proves count = 0 when taken and 0 < count on fall-through.
    """
    k = loop.guard
    if k is None:
        raise LoopGap(loop.head, "expected guard")
    sf, _, src = rows[k].fields
    width = 64 if sf else 32
    if src != loop.guard_source or width != loop.counter.width:
        raise LoopGap(k, "stale guard operand", "contradiction")
    n = _term(count)
    predicate = f"{n} = 0" if taken else f"0 < {n}"
    test = "beq_iff_eq.mpr guardBound" if taken else "by simp [Nat.ne_of_gt guardBound]"
    return f"""  have guardBound : {predicate} := {_term(bound)}
  have guardTest := Loop.zero{width} (n := {n}) t.g {src} (by decide) {_term(counter)}
  have branchTest := guardTest.trans (show ({n} == 0) = {str(taken).lower()} from {test})
""" + _edge(rows, k, loop.exit, taken, guard=True, placed=placed, scope=scope, good=good, det=det)


def emit_latch(rows, loop, snapshot_steps, *, taken, count, counter, index="i",
               bound="hi", placed="placement", scope="P", good="good", det="det"):
    """counter is the equation for the register just before the flag writer.
    For CMP it is first + step * (i+1). For SUBS it is n - i.
    snapshot_steps comes from render_blocks for the block ending at the latch.
    """
    c, k = loop.counter, loop.latch
    if rows[k].tag != "condBranch" or rows[k].fields[1] != 1:
        raise LoopGap(k, "expected B.NE")
    test = rows[c.test]
    if test.tag != "subsImm" or test.fields[2] != c.reg:
        raise LoopGap(c.test, "expected SUBS or CMP on counter")
    if not snapshot_steps or snapshot_steps[-1][0] != k-1:
        raise LoopGap(k, "missing pre-branch snapshot", "missing evidence")
    matches = [pre for word, _, pre, _ in snapshot_steps if word == c.test]
    if len(matches) != 1 or len(matches[0]) != 4:
        raise LoopGap(c.test, "missing flag writer snapshot", "missing evidence")
    g, sp, _, _ = matches[0]
    x = "⟨" + ", ".join(map(str, test.fields)) + "⟩"
    u = f"(snapRegs (pcAt base {c.test}) {g} {sp} 0#4)"
    i, n = _term(index), _term(count)
    args = f"(n := {n}) (i := {i}) {x} {u}"
    if test.fields[1] == 31 and c.width == 64 and c.start is not None and c.step > 0:
        eq = (f"Loop.compare64 {args} {c.start} {c.step} inRange "
              f"(by decide) rfl (by decide +kernel) {_term(counter)}")
    elif test.fields[1] == c.reg and c.step == -1 and c.limit == 0:
        sf = "rfl" if c.width == 64 else "(by decide)"
        eq = (f"(Loop.countdown{c.width} {args} inRange {sf} "
              f"(by decide +kernel) {_term(counter)}).2")
    else:
        raise LoopGap(c.test, "unsupported tested recurrence")
    relation = "<" if taken else "="
    outcome = "decide_eq_true direction" if taken else "decide_eq_false (by omega)"
    return f"""  have direction : {i}+1 {relation} {n} := {_term(bound)}
  have inRange : {i} < {n} := by omega
  have latchTest := {eq}
  have branchTest := latchTest.trans
    (show decide ({i}+1 < {n}) = {str(taken).lower()} from {outcome})
""" + _edge(rows, k, loop.head, taken, guard=False, placed=placed, scope=scope, good=good, det=det)
