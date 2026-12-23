# SPDX-License-Identifier: Apache-2.0
"""Emit a common path choice for a pure value transition and its exact cost."""
from dataclasses import dataclass

from .compose import Gap
from .value_trace import SIGNED_LT, Term, var


@dataclass(frozen=True)
class Choice:
    predicate: Term
    yes: object
    no: object


def tree(segments, depth=0):
    """Every split must account for both successors of the same instruction."""
    if len(segments) == 1 and len(segments[0].tests) == depth:
        return segments[0]
    tests = [s.tests[depth] for s in segments if len(s.tests) > depth]
    if len(tests) != len(segments) or not tests:
        raise ValueError("missing or duplicate terminal path")
    t = tests[0]
    if (len({(x.word, x.source, x.bits, x.predicate) for x in tests}) != 1 or
            {x.taken for x in tests} != {True, False}):
        raise Gap(t.word, "branch", "join", "incomplete or mismatched comparison")
    def side(b):
        return tree(tuple(s for s in segments if s.tests[depth].taken == b), depth+1)
    return Choice(t.predicate, side(True), side(False))


def product(values):
    return "(" + ", ".join(values) + ")"


class Emitter:
    """Only compiler-created names occur in the generated expressions."""

    def __init__(self, program, abi, plan):
        self.program, self.abi, self.plan = program, abi, plan
        self.setup = tree((plan.entry, *plan.bypass))
        self.body = tree(plan.body)
        self.vars = {}
        self.inputs = []
        for i, (label, bits, _, length) in enumerate(abi.arguments):
            name = f"a{i}"
            ty = f"BitVec {bits}"
            if length is None:
                self.vars[var(label)] = name + ".toNat"
            else:
                ty = f"List ({ty})"
                self.vars[var(label)] = name
                self.vars[var(label + ".length")] = name + ".length"
            self.inputs.append((name, ty))
        for i, label in enumerate(abi.values):
            self.vars[var(label)] = f"v{i}"

    def term(self, x):
        if x.op == "var":
            return self.vars[x]
        if x.op == "lit":
            return str(x.args[0])
        xs = [self.term(a) for a in x.args]
        if x.op == "read":
            return f"({xs[0]}[{xs[1]}]?.getD 0).toNat"
        if x.op == "if":
            return f"(if {xs[0]} then {xs[1]} else {xs[2]})"
        if x.op == SIGNED_LT:
            bits = xs[2]
            return f"((BitVec.ofNat {bits} {xs[0]}).toInt < (BitVec.ofNat {bits} {xs[1]}).toInt)"
        if x.op not in ("=", "<", "+", "-", "/"):
            raise ValueError("unrecognized value operation")
        return f"({xs[0]} {x.op} {xs[1]})"

    def route(self, node):
        if isinstance(node, Choice):
            return (f"(if {self.term(node.predicate)} then {self.route(node.yes)} "
                    f"else {self.route(node.no)})")
        path = self.program.paths[node.index]
        if path.returns:
            result = ".inl " + self.term(node.get(self.abi.result))
        else:
            result = ".inr " + product(self.term(node.get(r)) for r in self.program.skeleton.carried)
        return f"({result}, {path.cost})"

    def emit(self):
        binders = " ".join(f"({n} : {t})" for n, t in self.inputs)
        count = len(self.abi.values)
        state = " × ".join(["Nat"] * count)
        unpack = product(f"v{i}" for i in range(count))
        return f"""abbrev Values := {state}

def start {binders} : (Nat ⊕ Values) × Nat :=
  {self.route(self.setup)}

def visit {binders} (v : Values) : (Nat ⊕ Values) × Nat :=
  let {unpack} := v
  {self.route(self.body)}
"""
