# SPDX-License-Identifier: Apache-2.0
"""Emit one selection tree for both the exact cost and its recorded proof."""
from dataclasses import dataclass
from textwrap import indent
from typing import Callable

from .loop_skeleton import Unsupported


@dataclass(frozen=True)
class Arm:
    index: int
    proof: str | Callable[[str, tuple], str]


@dataclass(frozen=True)
class Impossible:
    """The consumer proves contradiction under the current visit bounds."""
    proof: str


@dataclass(frozen=True)
class Split:
    test: str
    yes: object
    no: object
    name: str = "hsel"


@dataclass(frozen=True)
class Join:
    cost: str
    proof: str


def _term(value):
    if not isinstance(value, str) or not value.strip():
        raise Unsupported("join requires a nonempty Lean expression or proof")
    return value


def _branch(tactics):
    return "· " + indent(tactics, "  ")[2:]


def _inline(value):
    if len(_term(value).splitlines(keepends=True)) != 1 or "\n" in value or "\r" in value:
        raise Unsupported("join cost requires a single line")
    return value


def select(program, kind, tree):
    """Emit one arm under existing bounds, e.g. inside Loop.foldReturn."""
    if kind not in ("skip", "enter", "back", "exit"):
        raise Unsupported(f"unknown loop path kind {kind}")
    return _select(program, kind, tree)


def _select(program, kind, tree, bound=()):
    if isinstance(tree, Impossible):
        return Join("0", _term(tree.proof))
    if isinstance(tree, Arm):
        i = tree.index
        if type(i) is not int or not 0 <= i < len(program.paths):
            raise Unsupported(f"{kind}: invalid path index {i}")
        path = program.paths[i]
        if path.kind != kind:
            raise Unsupported(f"{kind}: path {i} is {path.kind}")
        lemma = f"path{i}." + ("finish" if path.returns else "body")
        proof = tree.proof
        if callable(proof):
            proof = proof(lemma, program.arguments(path))
        return Join(str(path.cost), _term(proof))
    if not isinstance(tree, Split):
        raise Unsupported(f"{kind}: expected Arm, Split or Impossible")
    test, name = _inline(tree.test), _term(tree.name)
    while name in bound:
        name += "_"
    yes, no = (_select(program, kind, child, (*bound, name)) for child in (tree.yes, tree.no))
    cost = f"(if {test} then {yes.cost} else {no.cost})"
    proof = [f"by_cases {name} : {test}"]
    for side, child in (("left", yes), ("right", no)):
        proof.append(_branch(f"simp only [ite_eq_{side} {name}]\n{child.proof}"))
    return Join(cost, "\n".join(proof))


def emit(program, inv, visits, choose, post, *, image="img"):
    """Produce the cost term and tactics for a Loop.ReturnedN goal.

    choose(kind, index_expression) generates a decision tree. Each leaf proves
    its contract under the generated bounds, including all actual path guards.
    The proof callback receives the composed lemma name and positional names
    after the snapshot. The index i is local to the back and exit arms.
    """
    if program.skeleton is None:
        raise Unsupported("loop join requires a loop head")
    inv, visits, post, image = map(_term, (inv, visits, post, image))
    arms = (("skip", "0", "hzero"), ("enter", "0", "hpos"),
            ("back", "i", "i hi"), ("exit", "i", "i hi"))
    _inline(visits)
    selected = [select(program, kind, choose(kind, i)) for kind, i, _ in arms]
    skip, enter, back, last = (item.cost for item in selected)
    costs = " ".join(f"(fun {'_' if cost.isdecimal() else 'i'} => {cost})"
                     for cost in (back, last))
    cost = f"Loop.returnCost {skip} {enter} {costs} ({visits})"
    proof = [f"refine Loop.joinReturn (head := site ({image}) {program.skeleton.head}) "
             f"(post := ({post})) (skipCost := {skip}) (enterCost := {enter}) "
             f"({inv}) ({visits}) {costs} ?_ ?_ ?_ ?_"]
    for (_, _, names), item in zip(arms, selected):
        proof.append(_branch(f"intro {names}\n{item.proof}"))
    return Join(cost, "\n".join(proof))
