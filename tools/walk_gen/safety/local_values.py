# SPDX-License-Identifier: Apache-2.0
"""Value of the word stored on each iteration of a counted local fill."""
from dataclasses import dataclass

from . import frame, local_array
from .loop_skeleton import Unsupported
from .transfer import writes


@dataclass(frozen=True)
class FillValue:
    word: int
    counter: int
    register: int
    count: int
    kind: str

    def render(self, entry=None):
        """Render the function used by LocalArray.prefixValues and Live.pushPrefix.

        For a stable operand the caller supplies its value on entry to the loop.
        The generated step must still prove that the store writes this value.
        """
        if self.kind == "counter":
            return "(BitVec.ofNat 64)"
        if self.kind == "zero":
            return "(fun _ => 0#64)"
        if self.kind == "invariant" and isinstance(entry, str) and entry.strip():
            return f"(fun _ => {entry})"
        raise Unsupported(f"word {self.word}: missing loop-entry value for x{self.register}")


def fill_value(rows, plan, i):
    """Only a checked counted loop writes the entire indicated prefix."""
    site = plan.sites.get(i)
    if (site is None or not site.store or not site.whole or site.bound is None
            or site.bound.latch is None):
        raise Unsupported(f"word {i}: expected a counted local store")
    current = frame.infer(rows, index_bound=local_array.index_bound)
    if local_array.analyze(rows, current, plan.array) != plan:
        raise Unsupported(f"word {i}: local fill plan disagrees with listing")
    bound = site.bound
    register, = current.accesses[i].lanes
    if register == bound.reg:
        kind = "counter"
    elif register == 31:
        kind = "zero"
    else:
        if any(register in writes(row) for row in rows[i:bound.latch + 1]):
            raise Unsupported(f"word {i}: loop changes stored operand x{register}")
        kind = "invariant"
    return FillValue(i, bound.reg, register, bound.count, kind)
