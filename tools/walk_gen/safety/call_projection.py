# SPDX-License-Identifier: Apache-2.0
"""Projection and memory-preservation proof terms shared by call segments."""
from textwrap import indent

from ..encodings import require


def equation(name, lhs, base, off, proof):
    require(isinstance(proof, str) and proof.strip(), "missing projection proof")
    return f"  have {name} : {lhs} = {base} + BitVec.ofInt 64 ({off}) :=\n" + indent(proof, "    ") + "\n"


def fill_steps(snapshots):
    """Expose the block's memory updates before applying the patch lemma."""
    writes = [post[-1] for _, _, pre, post in snapshots if pre[-1] != post[-1]]
    if not writes:
        return ""
    names = " ".join(view.lstrip("(").split()[0] for view in reversed(writes))
    return (f"    change Standalone.Filled P {writes[-1]}\n"
            f"    unfold {names}\n" + "    apply Standalone.Filled.patchAt\n" * len(writes))
