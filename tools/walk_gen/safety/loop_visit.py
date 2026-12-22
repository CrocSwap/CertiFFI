# SPDX-License-Identifier: Apache-2.0
"""Render a counted call join from decoded rows and generated segment proofs."""
from dataclasses import dataclass
from textwrap import dedent, indent

from .loop import LoopGap, infer_loops


@dataclass(frozen=True)
class Costs:
    word: int
    count: int
    first: int
    length: int
    back: int
    last: int

    @property
    def total(self):
        return self.first + (self.count-1)*(self.length+self.back) + self.length + self.last


def costs(rows, loop, *, child_steps):
    """Count from caller entry through fall-through. A child cost includes
    BL and RET. Prior loops require a separate composition.
    """
    if loop.guard is not None or loop.count is None or loop.count <= 0:
        raise LoopGap(loop.head, "expected an unguarded positive constant count")
    if len(loop.calls) != 1:
        raise LoopGap(loop.head, "expected one BL in the loop")
    site, = loop.calls
    if not 0 <= loop.head <= site < loop.latch < len(rows)-1:
        raise LoopGap(site, "invalid join bounds", "contradiction")
    calls = [i for i, r in enumerate(rows[:loop.latch]) if r.flow == "call"]
    if [i for i in calls if i >= loop.head] != [site]:
        raise LoopGap(site, "stale call index", "contradiction")
    for i in calls:
        n = child_steps.get(i)
        if type(n) is not int or n < 2:
            raise LoopGap(i, "need child cost including BL and RET", "missing evidence")
    for i, row in enumerate(rows[:loop.latch]):
        if row.flow == "call" and row.tag == "bl" and row.targets[1:] == (i+1,):
            continue
        if row.flow != "next" or row.targets != (i+1,):
            raise LoopGap(i, "nonlinear prefix or early exit")
    branch = rows[loop.latch]
    if branch.targets != (loop.head, loop.exit):
        raise LoopGap(loop.latch, "stale exit edge", "contradiction")
    first = site + sum(child_steps[i]-1 for i in calls if i < site)
    last = loop.latch - site
    return Costs(site, loop.count, first, child_steps[site], last+site-loop.head, last)


def _expr(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("missing Lean expression")
    return "(" + x.strip() + ")"


def _proof(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("missing segment proof")
    return indent(dedent(x).strip(), "      ")


def emit_join(rows, loop, *, child_steps, preserves, name, value, memory, facts,
              row, values, active, pre, post, result, start, invoke, again, leave,
              plan="plan", env="E", scope="P", entry="s", context="ctx"):
    """Emit a local tactic fragment under an open CallSafety namespace.

    value : Acc → Nat → Prop and memory : State → Acc → Prop connect the value
    invariant to the reached state. facts : Nat → StateSnap → State → Prop
    supplies register and live-byte facts. Generated segment tactics fill
    start, invoke, again and leave. The latter three bind i, hi, t, u,
    hLoop, p and log. The tails also bind src, dst, out and visit.
    """
    if not name.isidentifier():
        raise ValueError("invalid join name")
    c = costs(rows, loop, child_steps=child_steps)
    if loop not in infer_loops(rows, preserves=preserves):
        raise LoopGap(loop.head, "stale recurrence", "contradiction")
    d = name + "Schedule"
    bindings = [
        ("plan", plan), ("E", env), ("scope", scope), ("entry", entry), ("row", row),
        ("base", context), ("values", values), ("active", active), ("pre", pre),
        ("post", post), ("result", result),
    ]
    fields = "\n".join(f"    {k} := {_expr(v)}" for k, v in bindings)
    site = """      let p := hLoop.reached
      have log := hLoop.log"""
    return f"""  let {name}Inv := fun i t u =>
    {_expr(facts)} i t u ∧ ∃ acc, {_expr(memory)} u acc ∧ {_expr(value)} acc i
  let {d} : LoopVisit.Schedule := {{
{fields}
    inv := {name}Inv
    first := {c.first}
    length := {c.length}
    back := {c.back}
    last := {c.last}
    finish := {_expr(context)}.locate {_expr(row)}.caller + {4*loop.exit}#64
  }}
  have {name}Word : {d}.row.word = {c.word} := rfl
  have {name}Count : {d}.row.count = {c.count} := rfl
  have {name} : {d}.Done := by
    refine LoopVisit.join {d} (by rw [{name}Count]; decide) ⟨?_, ?_, ?_, ?_⟩
    ·
{_proof(start)}
    · intro i hi t u hLoop
{site}
{_proof(invoke)}
    · intro i hi t u hLoop src dst out visit
{site}
{_proof(again)}
    · intro i hi t u hLoop src dst out visit
{site}
{_proof(leave)}
"""
