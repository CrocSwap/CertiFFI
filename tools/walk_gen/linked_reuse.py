# SPDX-License-Identifier: Apache-2.0
"""Checked ABI descriptions for linked, counted contracts."""
from dataclasses import dataclass, replace
import re
from typing import Callable

from . import linked_address, linked_join, linked_sites
from .cli import camel_name
from .encodings import require
from .linked_loop_join import loop_join
from .record_region import linked_regions


@dataclass(frozen=True)
class Entry:
    symbol: str
    family: str
    contract: str
    pre: str
    post: str
    args: tuple  # (name, X register, footprint in bytes, access mode)
    frame: int
    stack: int
    constants: tuple = ()  # (image field, byte displacement)

    def __post_init__(self):
        names = [self.family, self.symbol, self.contract, self.pre, self.post]
        names.extend(arg[0] for arg in self.args)
        names.extend(field for field, _ in self.constants)
        require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", n) for n in names),
                "expected an identifier, not an expression")
        require(0 <= self.frame <= self.stack and self.frame % 16 == self.stack % 16 == 0,
                "invalid local or transitive stack")
        require(len(set(a[0] for a in self.args)) == len(self.args), "duplicate argument name")
        require(len(set(a[1] for a in self.args)) == len(self.args), "duplicate argument register")
        for _, reg, n, mode in self.args:
            require(0 <= reg < 8 and ((mode == "value" and n == 0) or
                    (mode in ("r", "w", "rw") and n > 0)), "invalid argument or buffer")


def lookup(entries, symbol):
    matches = [e for e in entries if e.symbol == symbol]
    require(len(matches) == 1, f"{symbol}: expected a unique ABI description")
    return matches[0]


def order(kernel, entries):
    """Resolve children first and check declared stack bounds on the actual call graph."""
    todo = {e.symbol: e for e in entries}
    require(len(todo) == len(entries), "duplicate contract")
    done = {}
    active = set()

    def visit(symbol):
        if symbol in done:
            return done[symbol]
        require(symbol in todo and symbol in kernel.rows, f"{symbol}: missing ABI or listing")
        require(symbol not in active, f"{symbol}: recursive call")
        active.add(symbol)
        entry = todo[symbol]
        rows = kernel.rows[symbol]
        require(rows[-1].tag == "ret" and rows[-1].fields == (30,), f"{symbol}: expected RET X30")
        require(kernel.frames[symbol] == entry.frame, f"{symbol}: local frame mismatch")
        calls = [kernel.edges[symbol, i] for i, r in enumerate(rows) if r.tag == "bl"]
        depth = max((visit(c).stack for c in calls), default=0)
        require(entry.frame + depth == entry.stack, f"{symbol}: child stack mismatch")
        require(sum(r.tag == "adrp" for r in rows) == len(entry.constants) <= 1,
                f"{symbol}: unexpected constant references")
        active.remove(symbol)
        done[symbol] = entry
        return entry

    for entry in entries:
        visit(entry.symbol)
    return tuple(done.values())


@dataclass(frozen=True)
class Family:
    """The shared join precedes any program-specific contract projection."""
    join: str = ""
    batch: Callable | None = None
    generate: Callable | None = None
    generate_calls: Callable | None = None

    def __post_init__(self):
        require(self.join in ("", "straight", "loop"), "unknown join strategy")
        require(self.join or self.batch or self.generate, "missing family generator")


def joined_symbols(entries, families):
    require(all(e.family in families for e in entries), "unknown ABI family")
    return tuple(e.symbol for e in entries if families[e.family].join)


def generate(program, kernel, out, entries, families, *, bodies=False):
    ordered = order(kernel, entries)
    joined_symbols(ordered, families)
    symbols = tuple(e.symbol for e in ordered)
    selected = replace(kernel, rows={s: kernel.rows[s] for s in symbols})
    linked_regions(kernel, selected, out)
    straight = [e.symbol for e in ordered if families[e.family].join == "straight"]
    linked_join.emit(program, kernel, out, straight)
    for name, family in families.items():
        group = [e for e in ordered if e.family == name]
        if group and family.batch:
            family.batch(program, kernel, out, group)
    incoming = symbols + tuple(s for s in program.segments if s != program.entry) if bodies else symbols
    linked_sites.generate(program, kernel, out, incoming)
    for entry in ordered:
        family = families[entry.family]
        for field, offset in entry.constants:
            name, text = linked_address.emit_one(program, kernel, entry.symbol, field, offset)
            require(name.endswith(".lean") and (out / name).parent == out, "invalid placement path")
            with (out / name).open("x", encoding="utf-8") as stream:
                stream.write(text)
        if family.join == "loop":
            target = out / "Joined" / (camel_name(entry.symbol) + ".lean")
            target.parent.mkdir(exist_ok=True)
            with target.open("x", encoding="utf-8") as stream:
                stream.write(loop_join(program, kernel, entry.symbol))
        if family.generate:
            family.generate(program, kernel, out, entry)
        if bodies and family.generate_calls:
            family.generate_calls(program, kernel, out, entry)
