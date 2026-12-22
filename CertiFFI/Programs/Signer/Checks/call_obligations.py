# SPDX-License-Identifier: Apache-2.0
"""Conservative obligation report. A generated file never closes an obligation."""
from dataclasses import asdict
from walk_gen.safety.loop import infer_loops
from walk_gen.safety.transfer import trace
from call_rows import inputs, infer


def obligations(functions, specs, census, plans, first_row):
    """Project even a partial row into operand, control and successor obligations."""
    from call_safety import predecessors
    rows, gaps = infer(functions, specs, census, plans, first_row)
    keeps, pages = inputs(functions, specs, census, plans, first_row)
    for c in sorted({j for j, _ in census["required"]}):
        plan = plans[specs[c].symbol]
        prior = {j: predecessors(specs[c].symbol, functions[c]["words"], (j,))
                 for j, _ in plan.calls if (c, j) in census["required"]}
        loops, steps = (), {}
        try:
            loops = infer_loops(plan.rows, preserves=keeps[c])
            steps = trace(plan.rows, calls=keeps[c], loops=loops, pages=pages[c])
        except ValueError:
            if any(k[0] == c for k in rows):
                raise
        for key in sorted(k for k in census["required"] if k[0] == c):
            _, i = key
            target = census["edges"][key]
            child = specs[target]
            row = rows.get(key)
            bounds = [dict(head=l.head, latch=l.latch, guard=l.guard, guard_source=l.guard_source,
                           count=l.count, counter=asdict(l.counter)) for l in loops if i in l.calls]
            expr = steps[i].before.regs if steps else (None,) * 32
            registers = {b.reg for b in (*child.buffers, *child.scalars) if b.reg is not None}
            registers.add(31)
            bindings = {str(r): asdict(expr[r]) if expr[r] else None for r in sorted(registers)}
            kind = ("selected" if key in census["selected"] else
                    "preceding" if key in census["prefix"] else "transitive")
            yield dict(caller=c, symbol=specs[c].symbol, word=i, child=target, target=child.symbol,
                       kind=kind, loops=bounds, resume=i+1, candidate=row, bindings=bindings,
                       status="unsupported form" if key in gaps else "missing evidence",
                       reason=gaps.get(key, "no checked visit from this entry through return"),
                       missing=["Return.Prefix", "Assembly.Ready.args", "Assembly.Ready.stack",
                                "Assembly.Ready.windows", "Assembly.Visit"],
                       blocked=[j for j, before in prior.items() if i + 1 in before],
                       parents=sorted(k for k in census["required"] if census["edges"][k] == c))
