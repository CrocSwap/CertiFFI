# SPDX-License-Identifier: Apache-2.0
"""Value annotations. Initializers and updates come from the generator only."""
from dataclasses import dataclass
import re

from ..encodings import require
from . import typed_spec as typed


@dataclass(frozen=True)
class ValueInterface:
    # (name, width in bits, register, optional array length register)
    arguments: tuple[tuple[str, int, int, int | None], ...]
    result: int
    values: tuple[str, ...]
    invariant: str
    measure: str

    @property
    def length(self):
        return self.arguments[0][3]

    @property
    def cases(self):
        if self.length is None:
            return ("zero", "scalar")
        return ("empty", "one", "above") if len(self.arguments) > 1 else ("empty", "one")

    def shape(self):
        args = [["Arg.scalar", bits, reg] if length is None else
                ["Arg.ro", bits, reg, ["Bound.length", length]]
                for _, bits, reg, length in self.arguments]
        return ["ValueShape.mk", ["list", "Arg", *args], self.result, 0]


def declared(source):
    return bool(re.search(r"\bkeeps\s+abi\s+loop\s*\(", typed._headers(source)))


def _term(text, keyword):
    start = re.match(rf"\s*{keyword}\s*\(", text)
    require(start, f"expected {keyword} (expression)")
    depth = 1
    for i in range(start.end(), len(text)):
        depth += (text[i] == "(") - (text[i] == ")")
        if depth == 0:
            expr = text[start.end():i].strip()
            require(expr, f"empty {keyword}")
            return expr, text[i+1:]
    raise ValueError(f"unterminated {keyword}")


def interfaces(source):
    layout, symbols = typed.declarations(source)
    text = typed._headers(source)
    matches = list(typed._ABI.finditer(text))
    require(len(matches) == len(symbols) == 1 and matches[0]["symbol"] == symbols[0],
            "expected one value loop with scalar arguments or one leading roArray")
    m = matches[0]
    require(bool(m["view"]) == bool(m["length"]) and m["bound"] != "endAt",
            "use length for the read-only array and no bound for scalars")
    require(m["frame"] == "0" and not m["ret"] and int(m["result"][1:]) < 18,
            "expected a word result in a caller register and frame zero")
    length = int(m["length"][1:]) if m["length"] else None
    args = [(m["name"], typed._bits(m["element"], length is not None),
             int(m["input"][1:]), length)]
    args.extend((name, typed._bits(t), int(reg[1:]), None)
                for name, t, reg in re.findall(typed._MORE, m["more"]))
    regs = [r for _, _, r, _ in args] + ([] if length is None else [length])
    require(max(regs) < 8 and len(set(regs)) == len(regs), "expected distinct x0 through x7")
    names, tail = _term(text[m.end():], "loop")
    values = tuple(names.split())
    require(all(re.fullmatch(typed._IDENT, v) and v != "_" for v in values),
            "expected space-separated loop value names")
    labels = [a[0] for a in args] + list(values)
    require(len(set(labels)) == len(labels), "loop values and arguments need distinct names")
    inv, tail = _term(tail, "invariant")
    rank, tail = _term(tail, "decreases")
    require(re.match(rf"\s*models\s+{typed._IDENT}(?:\.{typed._IDENT})*\b", tail),
            "expected models after decreases, without extra premises")
    return layout, {symbols[0]: ValueInterface(tuple(args), int(m["result"][1:]), values, inv, rank)}


@dataclass(frozen=True)
class Edge:
    """Display data from one generated path. Never elaborated as Lean source."""
    name: str
    guard: str
    # A tuple updates every value simultaneously. A single expression returns.
    outcome: tuple[str, ...] | str


@dataclass(frozen=True)
class Preview:
    initial: tuple[str, ...]
    edges: tuple[Edge, ...]
    bypass: tuple[Edge, ...] = ()
    definitions: tuple[str, ...] = ()

    def render(self, header: ValueInterface, model: str, remaining=None):
        """Show only named residuals when the prover has supplied an inventory."""
        values = header.values

        def state(items):
            require(isinstance(items, tuple) and len(items) == len(values) and
                    all(isinstance(x, str) and x.strip() for x in items),
                    "missing or ambiguous binding for " + ", ".join(values))
            return "(" + ", ".join(items) + ")"

        names = [edge.name for edge in self.bypass + self.edges]
        require(len(set(names)) == len(names) and all(names), "ambiguous path labels")
        require(self.edges, "no path from the loop head")
        args = " ".join(a[0] for a in header.arguments)
        current, start = state(values), state(self.initial)
        lines = [f"loop {current} initially {start}", f"I{current} = {header.invariant}",
                 f"rank{current} = {header.measure}"]
        goals = {}

        def finish(edge, premise):
            require(isinstance(edge.outcome, str) and edge.outcome.strip(),
                    f"missing return value on {edge.name}")
            goals["return." + edge.name] = f"{premise} ⊢ {edge.outcome} = {model} {args}"

        for edge in self.bypass:
            finish(edge, edge.guard)
            lines.append(f"before entry if {edge.guard} return {edge.outcome}")
        entry = " ∧ ".join(f"¬({e.guard})" for e in self.bypass)
        goals["init"] = f"{entry} ⊢ I{start}".strip()
        lines.extend(self.definitions)
        for edge in self.edges:
            premise = f"I{current}, {edge.guard}"
            if isinstance(edge.outcome, tuple):
                update = state(edge.outcome)
                lines.append(f"if {edge.guard} continue with {update}")
                goals["preserve." + edge.name] = f"{premise} ⊢ I{update}"
                goals["decrease." + edge.name] = f"{premise} ⊢ rank{update} < rank{current}"
            else:
                finish(edge, premise)
                lines.append(f"if {edge.guard} return {edge.outcome}")
        if remaining is not None:
            remaining = set(remaining)
            require(remaining <= goals.keys(), "unknown value obligation")
            lines.extend(f"{key}  {goal}" for key, goal in goals.items() if key in remaining)
        return "\n".join(lines)
