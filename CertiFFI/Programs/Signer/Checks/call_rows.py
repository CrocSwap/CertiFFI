# SPDX-License-Identifier: Apache-2.0
"""Select ECDSA roots and candidate ABI preservation. Neither implies a live grant."""
from generate import PROGRAM, require
from walk_gen.safety.layout import pages
from walk_gen.safety.rows import candidates, emit_row


def inputs(functions, specs, census, plans, first_row):
    keeps, globals_ = {}, {}
    for (c, i), t in census["edges"].items():
        # These are proposed register equalities for the transfer pass.
        # Every use still needs a projection from the actual child execution.
        keeps.setdefault(c, {})[i] = frozenset(range(30)) - set(specs[t].clobbers) | {31}
    for c in sorted({j for j, _ in census["required"]}):
        rows = plans[specs[c].symbol].rows
        globals_[c] = pages(rows, functions[c]["va"], {32: first_row})
    return keeps, globals_


def infer(functions, specs, census, plans, first_row):
    keeps, globals_ = inputs(functions, specs, census, plans, first_row)
    rows, gaps = candidates(functions, specs, required=census["required"],
                            preserves=keeps, pages=globals_)
    require(not rows.keys() & gaps.keys() and rows.keys() | gaps.keys() == census["required"],
            "candidate partition mismatch")
    for (c, i), r in rows.items():
        t = census["edges"][c, i]
        require((r["caller"], r["word"], r["target"]) == (c, i, t), "row edge mismatch")
        require(r["depth"] == plans[specs[t].symbol].depth, "candidate depth mismatch")
    return rows, gaps


def emit(rows, caller):
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    parts = [f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Context

@[expose] public noncomputable section
namespace {ns}
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
"""]
    for (c, i), row in sorted(rows.items()):
        if caller == c:
            parts.append(emit_row(row))
            name = f"row{c}_{i}"
            # Symbol and root declarations are independent of the iteration bound.
            # Reduce only that proposition to closed data, never the actual row.
            params = check = ""
            if row["count"] is None:
                params = " (n : Nat)"
                check = f"  change declared ({name} 0)\n"
                name = f"({name} n)"
            parts.append(f"""theorem declared{c}_{i}{params} : declared {name} := by
{check}  unfold declared
  decide +kernel
""")
    parts.append(f"end {ns}\nend\n")
    return "\n".join(parts)
