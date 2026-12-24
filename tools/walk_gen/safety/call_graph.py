# SPDX-License-Identifier: Apache-2.0
"""Direct calls between the declared functions of one linked image.

Read from decoded branch targets. The checks give early messages. They prove
nothing: in Lean a caller still needs the certificate of the function it reaches.
"""
from dataclasses import dataclass

from . import flags
from .compose import Gap


@dataclass(frozen=True)
class Call:
    caller: str
    word: int
    tag: str      # bl, or jump for a tail call
    target: int   # absolute address
    callee: str

    @property
    def tail(self):
        return self.tag == "jump"


def sites(rows, pc):
    """Yield (word, tag, address) for each direct transfer that leaves the listing."""
    for i, row in enumerate(rows):
        if row.tag == "bl":
            yield i, row.tag, pc + 4 * row.targets[0]
        elif row.flow in ("jump", "branch"):
            for target in row.targets:
                if not 0 <= target < len(rows):
                    yield i, row.tag, pc + 4 * target


def _gap(name, word, tag, reason):
    return Gap(word, tag, "call", f"in {name}: {reason}")


def calls(name, rows, pc, declared, symbols, chosen=lambda address: ()):
    """Resolve every call of one function.

    `declared` maps certified names to entry addresses. `symbols` maps entry
    addresses to all function names of the ELF, for the messages. `chosen` gives
    the names behind the stub of a function that is picked at start (IFUNC).
    """
    entries = {address: callee for callee, address in declared.items()}
    found = []
    for word, tag, address in sites(rows, pc):
        if tag not in ("bl", "jump"):
            raise _gap(name, word, tag, f"conditional branch to {address:#x} outside the function")
        if tag == "bl" and word + 1 == len(rows):
            raise _gap(name, word, tag, "a call is the last instruction, so it would return past "
                                        "the end of the function")
        callee = entries.get(address)
        if callee is None:
            if other := symbols.get(address, set()) - {""}:
                raise _gap(name, word, tag, flags.callee(other))
            if other := chosen(address):
                raise _gap(name, word, tag, flags.callee(other, chosen=True))
            raise _gap(name, word, tag, f"target {address:#x} is not the entry of a function in the ELF")
        found.append(Call(name, word, tag, address, callee))
    return tuple(found)


def check(graph):
    """`graph` maps each declared function, in file order, to its calls."""
    position = {name: i for i, name in enumerate(graph)}
    done, path = set(), []

    def visit(name):
        path.append(name)
        for call in graph[name]:
            if call.callee in path:
                cycle = " → ".join([*path[path.index(call.callee):], call.callee])
                raise _gap(name, call.word, call.tag, f"recursive call {cycle}. "
                                                      "Recursion is not supported")
            if call.callee not in done:
                visit(call.callee)
        done.add(path.pop())

    for name in graph:
        if name not in done:
            visit(name)
    for name, found in graph.items():
        for call in found:
            if position[call.callee] > position[name]:
                raise _gap(name, call.word, call.tag, f"calls {call.callee}, which is certified later. "
                                                      f"Move the certify line of {call.callee} before {name}")


def reaches(calls, name):
    """The functions that `name` reaches, the deepest first, as known_call lists them."""
    found = []
    for site in calls[name]:
        found += [x for x in (*reaches(calls, site.callee), site.callee) if x not in found]
    return found
