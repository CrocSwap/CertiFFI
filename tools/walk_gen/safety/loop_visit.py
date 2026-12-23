# SPDX-License-Identifier: Apache-2.0
"""Render a counted call join from decoded rows and generated segment proofs."""
from dataclasses import dataclass
from textwrap import dedent, indent

from .loop import LoopGap, infer_loops


@dataclass(frozen=True)
class Costs:
    word: int
    count: int | None
    first: int
    length: int | None
    back: int
    last: int
    skip: int | None

    @property
    def total(self):
        if self.count is None or self.length is None:
            raise ValueError("symbolic duration")
        if self.count == 0:
            return self.skip
        return self.first + (self.count-1)*(self.length+self.back) + self.length + self.last


def costs(rows, loop, *, child_steps, counted=False):
    """Count from caller entry through fall-through. A child cost includes
    BL and RET. Prior loops require a separate composition. In counted
    mode, the loop child supplies its own duration at each visit.
    """
    if loop.guard is None and (loop.count is None or loop.count <= 0):
        raise LoopGap(loop.head, "expected a positive constant count")
    if len(loop.calls) != 1:
        raise LoopGap(loop.head, "expected one BL in the loop")
    site, = loop.calls
    if not 0 <= loop.head <= site < loop.latch < len(rows)-1:
        raise LoopGap(site, "invalid join bounds", "contradiction")
    calls = [i for i, r in enumerate(rows[:loop.latch]) if r.flow == "call"]
    if [i for i in calls if i >= loop.head] != [site]:
        raise LoopGap(site, "stale call index", "contradiction")
    if counted and loop.guard is not None:
        raise LoopGap(loop.guard, "guarded loop with variable child duration")
    for i in calls:
        if i == site and counted:
            continue
        n = child_steps.get(i)
        if type(n) is not int or n < 2:
            raise LoopGap(i, "need child cost including BL and RET", "missing evidence")
    for i, row in enumerate(rows[:loop.latch]):
        if i == loop.guard and row.tag == "cbz" and row.targets == (loop.exit, i+1):
            continue
        if row.flow == "call" and row.tag == "bl" and row.targets[1:] == (i+1,):
            continue
        if row.flow != "next" or row.targets != (i+1,):
            raise LoopGap(i, "nonlinear prefix or early exit")
    branch = rows[loop.latch]
    if branch.targets != (loop.head, loop.exit):
        raise LoopGap(loop.latch, "stale exit edge", "contradiction")
    first = site + sum(child_steps[i]-1 for i in calls if i < site)
    last = loop.latch - site
    skip = None if loop.guard is None else first - site + loop.guard + 1
    length = None if counted else child_steps[site]
    return Costs(site, loop.count, first, length, last+site-loop.head, last, skip)


def _expr(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("missing Lean expression")
    return "(" + x.strip() + ")"


def _proof(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("missing segment proof")
    return indent(dedent(x).strip(), "      ")


def emit_join(rows, loop, *, child_steps, preserves, name, value=None, memory=None, facts,
              row, values, active, pre, post, result, start, invoke, again, leave,
              count=None, skip=None, counted=False, plan="plan", env="E", scope="P", entry="s", context="ctx",
              schedule=None):
    """Emit a local tactic fragment under an open CallSafety namespace.

    value : Acc → Nat → Prop and memory : State → Acc → Prop connect the value
    invariant to the reached state. Omit both for a pure visit trace.
    With schedule supplied, return (definition body, tactics using that term).
    facts : Nat → StateSnap → State → Prop
    supplies register and live-byte facts. Generated segment tactics fill
    start, invoke, again and leave. The latter three bind i, hi, t, u,
    hLoop, p and log. The tails also bind src, dst, out and visit. A guarded
    loop requires skip (tactics binding hZero) and a symbolic count requires
    count (Lean expression). The positive arm then binds hPositive.
    In counted mode post is the relational postcondition indexed by i, the pre-link
    state u and child length n. The three noninitial tactics bind spent and both
    tails also bind n, which excludes the link step.
    """
    if not name.isidentifier():
        raise ValueError("invalid join name")
    c = costs(rows, loop, child_steps=child_steps, counted=counted)
    if loop not in infer_loops(rows, preserves=preserves):
        raise LoopGap(loop.head, "stale recurrence", "contradiction")
    d = name + "Schedule"
    bindings = [
        ("plan", plan), ("E", env), ("scope", scope), ("entry", entry), ("row", row),
        ("base", context), ("values", values), ("active", active), ("pre", pre),
        ("relation" if counted else "post", post), ("result", result),
    ]
    fields = "\n".join(f"    {k} := {_expr(v)}" for k, v in bindings)
    api = "LoopCounted" if counted else "LoopVisit"
    params = "i hi spent t u hLoop" if counted else "i hi t u hLoop"
    tail = params + (" n" if counted else "") + " src dst out visit"
    if not counted:
        fields += f"\n    length := {c.length}"
    site = """      let p := hLoop.reached
      have log := hLoop.log"""
    if (c.count is None) != (count is not None):
        raise ValueError("need a count expression exactly for symbolic loops")
    bound = _expr(count) if count is not None else str(c.count)
    if c.skip is None:
        if skip is not None:
            raise ValueError("unguarded loop has no bypass")
        goal = f"{d}.Done"
        intro = f"    refine {api}.join {d} (by rw [{name}Count]; decide) ⟨?_, ?_, ?_, ?_⟩"
    else:
        goal = f"{d}.Guarded {c.skip}"
        intro = f"""    refine LoopVisit.guarded {d} {c.skip} ?_ ?_
    · intro hZero
{_proof(skip)}
    intro hPositive
    refine ⟨?_, ?_, ?_, ?_⟩"""
    inv = _expr(facts)
    if memory is not None or value is not None:
        inv = (f"fun i t u => {inv} i t u ∧ ∃ acc, "
               f"{_expr(memory)} u acc ∧ {_expr(value)} acc i")
    definition = f"""{{
{fields}
    inv := {inv}
    first := {c.first}
    back := {c.back}
    last := {c.last}
    finish := {_expr(context)}.locate {_expr(row)}.caller + {4*loop.exit}#64
  }}"""
    term = definition if schedule is None else _expr(schedule)
    tactics = f"""  let {d} : {api}.Schedule := {term}
  have {name}Word : {d}.row.word = {c.word} := rfl
  have {name}Count : {d}.row.count = {bound} := rfl
  have {name} : {goal} := by
{intro}
    ·
{_proof(start)}
    · intro {params}
{site}
{_proof(invoke)}
    · intro {tail}
{site}
{_proof(again)}
    · intro {tail}
{site}
{_proof(leave)}
"""
    return tactics if schedule is None else (definition, tactics)
