# SPDX-License-Identifier: Apache-2.0
"""Generate step indices for recorded contracts on a linked call graph.

Fixed trip counts are obligations for the loop proofs. The indices include
BL in the caller and RET in the child. No certificate follows from arithmetic
alone. Lean must construct the corresponding RecordedContractN.
"""
from functools import lru_cache

from .cli import camel_name
from .encodings import require


def costs(program, kernel):
    fixed, counted = dict(program.fixed), set(program.counted)
    require((fixed.keys() | counted) <= kernel.rows.keys() and program.entry not in counted,
            "invalid linked loop policy")
    calls = {(f, i) for f, rows in kernel.rows.items() for i, row in enumerate(rows)
             if row.tag == "bl"}
    require(calls == kernel.edges.keys(), "incomplete call graph")
    program.reachable(kernel)
    active = set()

    @lru_cache(None)
    def visit(f, arg=None):
        require(f not in active, "recursive call graph")
        active.add(f)
        rows = kernel.rows[f]
        ends = [i for i, r in enumerate(rows) if r.tag == "ret"]
        require(len(ends) == 1 and rows[ends[0]].fields == (30,) and
                (ends[0] == len(rows)-1 or
                 (f == program.entry and ends[0] == len(rows)-2 and rows[-1].tag == "sb")),
                f"{f}: expected terminal RET X30")
        end = ends[0]
        loops, guards = [], []
        for i, r in enumerate(rows[:end]):
            if r.tag == "condBranch":
                head, tail = r.targets
                require(r.fields[-1] == 1 and 0 <= head < i and tail == i+1 and
                        (not loops or loops[-1][1] < head), f"{f}: expected disjoint B.NE loops")
                loops.append((head, i))
            elif r.tag == "cbz":
                guards.append(i)
            else:
                require(r.flow == "next" or r.tag == "bl", f"{f}: unexpected control flow")
        if f in counted:
            require(arg and len(guards) == len(loops) == 1, f"{f}: missing positive count or guard")
            g, (a, b) = guards[0], loops[0]
            guard = rows[g]
            require(g < a and guard.fields[::2] == (0, 2) and guard.targets == (b+1, g+1),
                    f"{f}: expected CBZ W2 around loop")
            trips = (arg,)
        else:
            require(not guards and arg is None, f"{f}: unexpected guard")
            trips = fixed.get(f, ())
        require(len(loops) == len(trips), f"{f}: wrong number of loop bounds")
        visits = [1] * (end+1)
        for (a, b), n in zip(loops, trips):
            visits[a:b+1] = [n] * (b-a+1)
        total = sum(visits)
        for i, r in enumerate(rows[:end]):
            if r.tag != "bl":
                continue
            child = kernel.edges[f, i]
            param = None
            if child in counted:
                mov = rows[i-1]
                require(i > 0 and mov.tag == "movz" and mov.fields[:2] == (0, 0) and
                        mov.fields[3] == 2 and mov.fields[2] > 0 and
                        not any(i in row.targets for row in rows if row.flow == "branch"),
                        f"{f}[{i}]: expected unconditional positive MOVZ W2")
                param = mov.fields[2]
            total += visits[i] * visit(child, param)
        active.remove(f)
        result[f, arg] = total
        return total

    result = {}
    visit(program.entry)
    return result


def emit_costs(program, kernel):
    values = costs(program, kernel)
    ns = program.gen + ".StepCounts"
    lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", "",
             "/-! Scheduled instruction counts through RET, including nested calls. -/",
             "@[expose] public section", "namespace " + ns, ""]
    names = set()
    for (symbol, arg), total in sorted(values.items()):
        name = camel_name(symbol) + ("" if arg is None else "_" + str(arg))
        require(name not in names, "colliding cost name")
        names.add(name)
        lines.append(f"def {name} : Nat := {total}")
    return "\n".join(lines + ["", "end " + ns, "end", ""])
