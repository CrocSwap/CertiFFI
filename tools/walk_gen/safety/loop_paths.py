# SPDX-License-Identifier: Apache-2.0
"""Enumerate control-flow segments for one loop or an acyclic routine.

A path stops before the next visit to the head, or after executing RET.
The edges are the selected non-sequential instructions, including both
outcomes of a conditional. A path is a candidate until its guards are proved.
"""
from dataclasses import dataclass

from .loop_skeleton import Unsupported


@dataclass(frozen=True)
class Path:
    kind: str
    words: tuple[int, ...]
    edges: tuple[tuple[int, int], ...]

    @property
    def cost(self):
        return len(self.words)

    @property
    def returns(self):
        return self.kind in ("skip", "exit", "straight")

    @property
    def before_ret(self):
        return self.cost - int(self.returns)


@dataclass(frozen=True)
class Segment(Path):
    """Part of a routine without loops, up to the word that runs next."""
    stop: int


def paths(rows, skeleton=None, entry=0):
    """Split at the head. Never cross another cycle or guess an indirect edge."""
    head = None if skeleton is None else skeleton.head
    if type(entry) is not int or not 0 <= entry < len(rows):
        raise Unsupported("invalid entry")
    if skeleton is not None and (type(head) is not int or not 0 <= head < len(rows)):
        raise Unsupported("invalid loop head")
    result = []

    def walk(start, body):
        stack = [(start, (), ())]
        while stack:
            i, words, edges = stack.pop()
            if i == head and (words or not body):
                result.append(Path("back" if body else "enter", words, edges))
                continue
            if type(i) is not int or not 0 <= i < len(rows):
                raise Unsupported(f"outside listing at word {i}")
            if i in words:
                raise Unsupported(f"cycle bypasses selected head at word {i}")
            r = rows[i]
            if r is None:
                raise Unsupported(f"missing decode at word {i}")
            seq = words + (i,)
            if r.tag == "ret":
                if r.flow != "indirect" or r.targets:
                    raise Unsupported(f"invalid return at word {i}")
                kind = "straight" if head is None else "exit" if body else "skip"
                result.append(Path(kind, seq, edges))
                continue
            arity = {"next": 1, "jump": 1, "branch": 2}.get(r.flow)
            if arity != len(r.targets) or r.tag in ("br", "blr", "bl"):
                raise Unsupported(f"unresolved transfer at word {i}")
            if r.flow != "jump" and r.targets[-1] != i+1:
                raise Unsupported(f"invalid fallthrough at word {i}")
            # If both arms have the same target their word and edge paths coincide.
            for target in reversed(tuple(dict.fromkeys(r.targets))):
                chosen = edges if r.flow == "next" else edges + ((i, target),)
                stack.append((target, seq, chosen))

    walk(entry, False)
    if head is not None:
        if not any(p.kind == "enter" for p in result):
            raise Unsupported("unreachable loop head")
        walk(head, True)
        if not {"back", "exit"} <= {p.kind for p in result}:
            raise Unsupported("loop requires both a back edge and an exit")
    return tuple(result)


def zero_registers(rows, path):
    """GPRs known zero at the end of this particular path.

    Use only full-width zero edges. A MOV may propagate this fact, but
    every write kills the old destination, including load writeback.
    The consumer still proves its result from the reached Lean state.
    """
    from .transfer import writes

    known = set()
    edges = dict(path.edges)
    for i in path.words[:path.before_ret]:
        row = rows[i]
        t, f = row.tag, row.fields
        if t in ("cbz", "cbnz"):
            if len(set(row.targets)) != 2 or edges.get(i) not in row.targets:
                raise Unsupported(f"missing or ambiguous zero-test edge at word {i}")
            if f[0] and f[-1] != 31 and (edges[i] == row.targets[0]) == (t == "cbz"):
                known.add(f[-1])
            continue
        move_zero = (t == "orr" and f[1] == 0 and f[3:5] == (0, 31)
                     and (f[2] == 31 or f[2] in known))
        known.difference_update(writes(row))
        if (move_zero or (t == "movz" and f[2] == 0)) and f[-1] != 31:
            known.add(f[-1])
    return frozenset(known)
