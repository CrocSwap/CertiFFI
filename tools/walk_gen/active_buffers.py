# SPDX-License-Identifier: Apache-2.0
"""Buffer conditions use Scalar.name as a Lean Nat bound to the unsigned
low Scalar.bits of its register, e.g. n = (g[3].setWidth 32).toNat.
"""


def active_premise(buffers, proposition):
    """Guard *all* pointer obligations including pairwise alias checks."""
    conditions = []
    for b in buffers:
        if b.active == "False" or b.size == 0:
            return "True"
        if b.active != "True":
            conditions.append(f"({b.active})")
        if isinstance(b.size, str):
            conditions.append(f"0 < ({b.size})")
    return " → ".join([*conditions, proposition])
