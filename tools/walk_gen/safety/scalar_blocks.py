# SPDX-License-Identifier: Apache-2.0
"""Split a scalar function without loops into blocks.

A path through n branches in a row is one of 2^n, so nothing here enumerates paths.
Every instruction belongs to one block and is executed at most once per call.
"""
from dataclasses import dataclass, replace

from .compose import Gap, Program, check_rows, compose, step_at
from .loop_paths import Segment

BRANCHES = ("condBranch", "cbz", "cbnz", "tbz", "tbnz")
_FORGET = ("cbz", "cbnz", "tbz", "tbnz", "jump")


def branched(rows):
    """Whether control ever leaves the straight line before the last word."""
    return any(row.flow != "next" for row in rows[:-1])


@dataclass(frozen=True)
class Node:
    """body runs without a decision, a jump included. last is a branch or RET, if any."""
    start: int
    body: tuple
    last: int | None
    kind: str
    successors: tuple
    steps: tuple = ()

    @property
    def words(self):
        return self.body + (() if self.last is None else (self.last,))


def order(rows):
    """Blocks with every predecessor before its successors."""
    for i, row in enumerate(rows):
        if row.flow == "call" or (row.flow == "indirect" and row.tag != "ret"):
            raise Gap(i, row.tag, "control", "unsupported control transfer")
        if any(not 0 <= j < len(rows) for j in row.targets):
            raise Gap(i, row.tag, "control", "target outside the function")
        if row.flow == "branch" and len(set(row.targets)) != 2:
            raise Gap(i, row.tag, "control", "both outcomes of the branch reach the same instruction")
    leaders = {0}.union(*(row.targets for row in rows if row.flow in ("branch", "jump")))

    def node(start):
        body, i = [], start
        while True:
            row = rows[i]
            if row.tag == "ret":
                return Node(start, tuple(body), i, "ret", ())
            if row.flow == "branch":
                return Node(start, tuple(body), i, "branch", tuple(row.targets))
            body.append(i)
            following, = row.targets
            if row.flow == "jump" or following in leaders:
                return Node(start, tuple(body), None, "next", (following,))
            i = following

    nodes, done, active = {}, [], set()
    stack = [(0, False)]
    while stack:
        i, leave = stack.pop()
        if leave:
            active.discard(i)
            done.append(nodes[i])
            continue
        if i in active:
            raise Gap(i, rows[i].tag, "control", "scalar code with a loop needs a loop clause")
        if i in nodes:
            continue
        nodes[i] = node(i)
        active.add(i)
        stack.append((i, True))
        stack.extend((j, False) for j in nodes[i].successors if j not in nodes or j in active)
    return tuple(reversed(done))


def _bound(nodes, steps, inputs, segments):
    """Every register and flag that is read must be set on each way to the reader."""
    ready = {0: frozenset(inputs) | {30}}
    for node in nodes:
        live = set(ready[node.start])
        for i in node.words:
            step = steps[i]
            missing = step.reads - live
            where = [s for s in segments if i in s.words]
            if missing:
                raise Gap(i, step.tag, "input", f"unbound registers {sorted(missing)}", paths=where)
            if step.flags_in and "NZCV" not in live:
                raise Gap(i, step.tag, "input", "unbound NZCV flags", paths=where)
            if step.tag in _FORGET:
                live.discard("NZCV")
            elif step.flags_out:
                live.add("NZCV")
            live |= step.writes
        for j in node.successors:
            ready[j] = ready.get(j, frozenset(live)) & live


def segments(node):
    """The recorded parts of a block. A branch has one part per outcome."""
    result = []
    if node.body:
        stop = node.successors[0] if node.last is None else node.last
        edges = ((node.body[-1], stop),) if node.last is None else ()
        result.append(Segment("block", node.body, edges, stop))
    if node.kind == "branch":
        result.extend(Segment("edge", (node.last,), ((node.last, j),), j) for j in node.successors)
    return result


def program(rows, inputs):
    """The recorded parts of a scalar function. compose handles a straight line."""
    rows = tuple(rows)
    if not branched(rows):
        return compose(rows, inputs=inputs)
    check_rows(rows)
    nodes = order(rows)
    unused = set(range(len(rows))) - {i for node in nodes for i in node.words}
    if unused:
        i = min(unused)
        raise Gap(i, rows[i].tag, "control", "instruction is never reached")
    parts = tuple(s for node in nodes for s in segments(node))
    steps = {i: step_at(i, row, [s for s in parts if i in s.words]) for i, row in enumerate(rows)}
    _bound(nodes, steps, inputs, parts)
    nodes = tuple(replace(node, steps=tuple(steps[i] for i in node.words)) for node in nodes)
    return Program(rows, None, nodes, parts, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i, row in enumerate(rows) if row.tag == "ret"), inputs)
