# SPDX-License-Identifier: Apache-2.0
"""Resolve a declared loop's predicates in the entry argument context."""
from dataclasses import dataclass
import re

from .encodings import require


@dataclass(frozen=True)
class ResolvedLoop:
    imports: tuple[str, ...]
    opens: tuple[str, ...]
    binders: str
    count: str
    invariant: str
    exit_relation: str


def _count(spec, count):
    """Only natural literals and ABI scalar counts with optional div/mod."""
    if type(count) is int:
        require(count >= 0, "negative loop count")
        return f"({count} : Nat)", ()
    match = re.fullmatch(r"(\w+)(?:\s*([/%])\s*([1-9][0-9]*))?", count)
    require(match is not None, f"unsupported count expression: {count}")
    name, op, divisor = match.groups()
    scalar = next((s for s in spec.scalars if s.name == name), None)
    require(scalar is not None, f"undeclared count: {name}")
    value = f"z.x{scalar.reg}.toNat"
    expr = f"{value} {op} {divisor}" if op else value
    return f"({expr})", ((name, value),)


def resolve_loop(plan, loop):
    """Keep the original Lean terms intact under local names.

    Named joins use a decreasing rank k, equal to the number of remaining
    back edges. The count-zero branch never enters the loop. Resolving a
    predicate supplies no proof of initialization, preservation or exit.
    """
    require(loop in plan.spec.loops, "loop does not belong to schedule")
    scope = loop.scope
    require(scope is not None, f"{plan.spec.symbol}[{loop.head}]: missing invariant scope")
    count, scalars = _count(plan.spec, loop.count)
    bindings = scalars + tuple((n, v.replace("{frame}", str(plan.spec.frame)))
                               for n, v in scope.bindings)
    used = {"z", "plan", "P", "loc", "remainingRank"}
    for name, value in scope.binders + bindings:
        require(re.fullmatch(r"[^\W\d]\w*", name) and name not in used and value.strip(),
                f"invalid or duplicate loop name: {name}")
        used.add(name)
    instances = set(scope.instances)
    require(instances <= dict(scope.binders).keys() and len(instances) == len(scope.instances),
            "unknown or repeated loop instance")
    binders = "(z : Args)" + "".join(f" [{n} : {t}]" if n in instances else f" ({n} : {t})"
                                   for n, t in scope.binders)
    lets = "".join(f"let {n} := {v}; " for n, v in bindings)

    def term(body, typ):
        require(body.strip(), "empty loop predicate")
        pred = f"({body} : Nat → {typ})"
        if scope.ascending:
            pred = f"fun remainingRank : Nat => {pred} ({count} - 1 - remainingRank)"
        return f"({lets}{pred})"

    inv = term(loop.invariant, "State → Prop")
    relation = term(loop.exit_relation, "Nat → State → Prop") if loop.exit_relation else ""
    return ResolvedLoop(scope.imports, scope.opens, binders, count, inv, relation)
