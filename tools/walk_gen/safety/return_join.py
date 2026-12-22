# SPDX-License-Identifier: Apache-2.0
"""Check the control rows supplied to the Lean call and return adapters.

These diagnostics are not execution evidence. In Lean the displacement
comes from CallRow and the return address comes from the actual snapshot.
"""
from dataclasses import dataclass, replace

from ..encodings import decode

_MASK = (1 << 64) - 1


@dataclass(frozen=True)
class Edge:
    caller: int
    word: int
    base: int
    instruction: int
    target: int
    lr: int

    def failure(self):
        """Return the first failing machine obligation and its two values."""
        row = decode(str(self.caller), self.word, self.instruction)
        if row.tag != "bl":
            raise ValueError(f"{self.caller}/{self.word}: expected direct BL, got {row.tag}")
        child, resume = ((self.base + 4 * i) & _MASK for i in row.targets)
        if child != self.target:
            return "target", child, self.target
        if resume != self.lr:
            return "lr", resume, self.lr
        return None

    def probe(self):
        """Keep the word fixed. Reject each mutation at its own equality."""
        where = f"{self.caller}/{self.word}"
        control = self.failure()
        if control:
            raise ValueError(f"{where}: bad control {control}")
        for field in ("target", "lr"):
            expected = getattr(self, field)
            changed = (expected + 4) & _MASK
            failure = replace(self, **{field: changed}).failure()
            if failure != (field, expected, changed):
                raise AssertionError(f"{where}: {field} mutation yielded {failure}")


def probe_rows(functions, edges, selected):
    """Use independent symbol addresses and the signed decoded displacement."""
    count = 0
    for caller, word in sorted(selected):
        if not 0 <= caller < len(functions):
            raise ValueError(f"{caller}/{word}: unknown caller")
        function = functions[caller]
        base, code = function["va"], function["words"]
        if not 0 <= word < len(code) - 1:
            raise ValueError(f"{caller}/{word}: missing caller continuation")
        child = edges.get((caller, word))
        if child is None or not 0 <= child < len(functions):
            raise ValueError(f"{caller}/{word}: missing or unknown callee")
        target = functions[child]["va"]
        Edge(caller, word, base, code[word], target,
             (base + 4 * word + 4) & _MASK).probe()
        count += 1
    if not count:
        raise ValueError("no selected call rows")
    return count
