# SPDX-License-Identifier: Apache-2.0
"""Low bits of a register expression, as a term over elements and scalars.

follow() records the operation of one instruction. low() returns the reduced
term together with a proof built from one CallSafety.StoreLoop.Low lemma per step.
"""
from dataclasses import dataclass

from .compose import Gap
from .exit_value import LIMIT
from .scalar_value import mask_value


@dataclass(frozen=True)
class Node:
    op: str
    width: int
    arg: object = None
    inputs: tuple = ()


def constant(value, width=64):
    return Node("const", width, value)


def _operand(nodes, reg, sf):
    """A register as an instruction reads it. Register 31 is zero."""
    if reg == 31:
        return constant(0, 64 if sf else 32)
    node = nodes.get(reg)
    return node if sf or node is None else Node("narrow", 32, None, (node,))


def _shifted(x, kind, amount, width):
    if not amount or x is None:
        return x
    return Node(("shl", "lshr", "ashr", "ror")[kind], width, amount, (x,))


def follow(row, nodes):
    """The operation performed by one instruction, or None if it cannot reach an element."""
    t, f = row.tag, row.fields
    sf = f[0]
    width = 64 if sf else 32

    def make(op, *inputs, arg=None):
        if any(x is None for x in inputs):
            return None
        node = Node(op, width, arg, inputs)
        return node if sf else Node("widen", 64, None, (node,))
    if t in ("movz", "movn"):
        value = f[2] << (16 * f[1])
        return constant(value ^ ((1 << width) - 1) if t == "movn" else value)
    if t in ("addImm", "subImm", "subsImm"):
        return make(t[:3], _operand(nodes, f[2], sf), constant(f[3] << (12 * f[4]), width))
    if t in ("andImm", "orrImm", "eorImm"):
        mask = constant(mask_value(sf, f[1], f[2], f[3]), width)
        return make({"and": "and", "orr": "or", "eor": "xor"}[t[:3]], _operand(nodes, f[4], sf), mask)
    if t in ("addShift", "subShift", "andShift", "orr", "eorShift", "bic", "orn"):
        _, kind, rm, amount, rn, _ = f
        left, right = _operand(nodes, rn, sf), _operand(nodes, rm, sf)
        if t == "orr" and rn == 31 and not amount and (sf or rm == 31):
            return constant(0) if rm == 31 else right
        op = {"addShift": "add", "subShift": "sub", "andShift": "and", "orr": "or", "eorShift": "xor",
              "bic": "bic", "orn": "orn"}[t]
        return make(op, left, _shifted(right, kind, amount, width))
    if t == "ubfm":
        _, n, r, s, rn, _ = f
        if s == width - 1:
            return make("lshr", _operand(nodes, rn, sf), arg=r) if r else make("same", _operand(nodes, rn, sf))
        if s + 1 == r:
            return make("shl", _operand(nodes, rn, sf), arg=width - r)
        return None
    if t == "extr" and f[2] == f[4]:
        return make("ror", _operand(nodes, f[4], sf), arg=f[3])
    if t == "rev":
        # The whole X register goes in, so the node has no width conversion of its own.
        x = _operand(nodes, f[2], 1)
        return None if x is None else Node("rev", width, None, (x,))
    if t == "madd":
        _, rm, ra, rn, _ = f
        x, y = _operand(nodes, rn, sf), _operand(nodes, rm, sf)
        if ra == 31:
            return make("mul", x, y)
        return make("madd", _operand(nodes, ra, sf), x, y)
    return None


SYMBOL = {"add": "+", "sub": "-", "mul": "*", "and": "&&&", "or": "|||", "xor": "^^^"}
CHECK = "(by decide)"


def _zero(node):
    return node.op == "const" and node.arg == 0


def _paren(text):
    """Compound terms carry their own parentheses, function applications do not."""
    return f"({text})" if " " in text and text[0] != "(" else text


def _width(node):
    """Declared width of a plain element or argument."""
    while node.op in ("narrow", "widen"):
        node, = node.inputs
    return node.arg.bits if node.op in ("load", "entry") else None


def low(node, k, i, row):
    """Return (term, proof of raw.setWidth k = term)."""
    def fail(why):
        raise Gap(i, row.tag, "array map", why)

    def sub(x, bits=k):
        return low(x, bits, i, row)
    op, w = node.op, node.width
    if op == "const":
        return f"{node.arg % (1 << k)}#{k}", CHECK
    if op == "load":
        bits = node.arg.bits
        name = f"e{node.arg.index}"
        if k == bits:
            inner = f"StoreLoop.Low.own {name}"
            return name, inner if bits == 64 else f"StoreLoop.Low.via {CHECK} ({inner})"
        return f"BitVec.setWidth {k} {name}", "rfl" if bits == 64 else f"StoreLoop.Low.via {CHECK} rfl"
    if op == "entry":
        name, bits = f"xs.{node.arg.field}", node.arg.bits
        if k == bits:
            return name, f"inp.value{node.arg.index}"
        if k < bits:
            return f"BitVec.setWidth {k} {name}", f"StoreLoop.Low.cut {CHECK} inp.value{node.arg.index}"
        fail(f"the tool cannot show that the result uses only the declared {bits} bits of X{node.arg.reg}. If the code "
             f"really uses higher bits, declare it BitVec {k}. If it does not, {LIMIT}")
    if op == "narrow":
        x, = node.inputs
        text, proof = sub(x)
        return text, f"StoreLoop.Low.via {CHECK} ({proof})"
    if op == "widen":
        x, = node.inputs
        if k <= 32:
            text, proof = sub(x)
            return text, f"StoreLoop.Low.via {CHECK} ({proof})"
        text, proof = sub(x, 32)
        return (f"BitVec.setWidth {k} {_paren(text)}",
                f"(StoreLoop.Low.via {CHECK} (StoreLoop.Low.at_width (StoreLoop.Low.arg ({proof}))))")
    if op == "same":
        fail("shift by zero")
    if op == "rev":
        x, = node.inputs
        text, proof = sub(x, w)
        whole = f"(StoreLoop.reverse{w} {text if ' ' not in text or text[0] == '(' else f'({text})'})"
        proof = f"StoreLoop.Low.rev{w} {CHECK + ' ' if w == 32 else ''}({proof})"
        if k == w:
            return whole, f"({proof}).trans (StoreLoop.Low.own _)"
        return f"BitVec.setWidth {k} {whole}", proof
    if op in ("lshr", "ashr", "ror"):
        x, = node.inputs
        text, proof = sub(x, w)
        name = text.removeprefix(f"BitVec.setWidth {w} ")
        if op == "lshr" and k < w and name != text and _width(x) == k:
            # The element was zero-extended, so nothing is shifted in from above.
            return (f"({name} >>> ({node.arg} : Nat))",
                    f"StoreLoop.Low.shr {node.arg} {CHECK} (StoreLoop.Low.arg ({proof}))")
        fun = {"lshr": "({} >>> ({} : Nat))", "ashr": "(BitVec.sshiftRight {} ({} : Nat))",
               "ror": "(BitVec.rotateRight {} ({} : Nat))"}[op]
        whole = fun.format(_paren(text), node.arg)
        proof = f"congrArg (fun x : BitVec {w} => {fun.format('x', node.arg)}) (StoreLoop.Low.arg ({proof}))"
        if k == w:
            return whole, f"(StoreLoop.Low.own _).trans ({proof})"
        return f"BitVec.setWidth {k} {whole}", f"StoreLoop.Low.at_width ({proof})"
    if op == "shl":
        x, = node.inputs
        text, proof = sub(x)
        return f"({_paren(text)} <<< ({node.arg} : Nat))", f"StoreLoop.Low.shl {node.arg} {CHECK} ({proof})"
    if op == "and" and node.inputs[1].op == "const":
        x, mask = node.inputs
        if mask.arg % (1 << k) == (1 << k) - 1:
            text, proof = sub(x)
            return text, f"StoreLoop.Low.masked {CHECK} ({proof})"
        scalar = x.inputs[0] if x.op == "narrow" else x
        if scalar.op == "entry" and scalar.arg.bits < k and mask.arg == (1 << scalar.arg.bits) - 1:
            text, proof = sub(x, scalar.arg.bits)
            return f"BitVec.setWidth {k} {text}", f"StoreLoop.Low.unmask (by decide) {CHECK} ({proof})"
    if op == "madd":
        c, x, y = map(sub, node.inputs)
        text = f"({c[0]} + {x[0]} * {y[0]})"
        proof = f"StoreLoop.Low.add {CHECK} ({c[1]}) (StoreLoop.Low.mul {CHECK} ({x[1]}) ({y[1]}))"
        if w == 32:
            proof = f"(StoreLoop.Low.at_width (StoreLoop.Low.madd32 _ _ _)).trans ({proof})"
        return text, proof
    x, y = node.inputs
    if op in ("bic", "orn"):
        right, inner = sub(y)
        if op == "orn" and _zero(x):
            return f"(~~~{_paren(right)})", f"StoreLoop.Low.mvn {CHECK} ({inner})"
        left, outer = sub(x)
        return (f"({left} {'&&&' if op == 'bic' else '|||'} ~~~{_paren(right)})",
                f"StoreLoop.Low.{'and' if op == 'bic' else 'or'} ({outer}) (StoreLoop.Low.not {CHECK} ({inner}))")
    right, inner = sub(y)
    if op == "or" and _zero(x):
        return right, f"StoreLoop.Low.mov ({inner})"
    if op == "sub" and _zero(x):
        return f"(-{_paren(right)})", f"StoreLoop.Low.neg {CHECK} ({inner})"
    left, outer = sub(x)
    text = f"({_paren(left)} {SYMBOL[op]} {_paren(right)})"
    side = "" if op in ("and", "or", "xor") else CHECK + " "
    proof = f"StoreLoop.Low.{op} {side}({outer}) ({inner})"
    if op == "mul" and w == 32:
        proof = f"(StoreLoop.Low.at_width (StoreLoop.Low.mul32 _ _)).trans ({proof})"
    return text, proof


def _arrays(node):
    if node.op == "load":
        return frozenset((node.arg.index,))
    return frozenset().union(*map(_arrays, node.inputs))


def element(node, bits, i, row):
    text, _ = low(node, bits, i, row)
    if text[0] == "(":
        text = text[1:-1]
    used = frozenset(x for x in _arrays(node) if f"e{x}" in text)
    return text, used
