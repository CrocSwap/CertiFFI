# SPDX-License-Identifier: Apache-2.0
"""Program-owned inputs for walk generation. No image facts are supplied here."""
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, fields
from functools import lru_cache
import json
from pathlib import Path
import re

from .encodings import require


def _unique(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate walk configuration key")
    return dict(pairs)


def _symbols(values):
    require(isinstance(values, (tuple, list)) and
            all(isinstance(s, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", s)
                for s in values), "invalid walk symbol")
    require(len(set(values)) == len(values), "duplicate walk symbol")
    return tuple(values)


@dataclass(frozen=True)
class Program:
    """The registry is ordered. Role names choose existing emitters, never proofs."""
    namespace: str
    roots: tuple = ()
    entry: str = ""
    roles: tuple = ()
    result_x0: tuple = ()
    fixed: tuple = ()
    counted: tuple = ()
    segments: tuple = ()
    pairs: tuple = ()
    alignments: tuple = ()
    field_prefix: str = ""
    scalar_prefix: str = ""
    result_module: str = "Card.Result"
    runtime_module: str = "Runtime"
    function_module: str = "Function"
    kernel_module: str = "CTKernel"
    card_module: str = "Card.CTKernel"

    # Linked image proofs may live in a different module than the listings.
    image_args: str = "ImageArgs"
    image_disjoint: str = "ImageDisjoint"
    recorded_module: str = "Function.Card.TableRecorded"
    placement_interface: str = "Function.Interface.Placement"
    placement_module: str = "Function.Placement"

    law_opens: tuple[str, ...] = ()

    def __post_init__(self):
        require(isinstance(self.namespace, str) and
                re.fullmatch(r"CertiFFI\.Programs\.[A-Z][a-zA-Z_0-9]*", self.namespace),
                "invalid program namespace")
        require(isinstance(self.kernel_module, str), "invalid kernel module")
        for module in (self.result_module, self.runtime_module, self.function_module,
                       self.card_module, self.kernel_module or self.function_module,
                       self.image_args, self.image_disjoint, self.recorded_module,
                       self.placement_interface, self.placement_module, *self.law_opens):
            require(isinstance(module, str) and
                    re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", module), "invalid owner module")
        _symbols(self.roots)
        for prefix in (self.field_prefix, self.scalar_prefix):
            if prefix:
                _symbols((prefix,))
        require(isinstance(self.entry, str), "invalid program entry")
        if self.entry:
            _symbols((self.entry,))
        for names in (self.counted, self.result_x0, self.segments, self.pairs):
            _symbols(names)
        _symbols(tuple(k for k, _ in self.roles))
        _symbols(tuple(v for _, v in self.roles))
        _symbols(tuple(k for k, _ in self.fixed))
        require(set(dict(self.roles)) <= {"hmac", "init", "next", "sign", "envelope", "replay",
                                          "double", "move", "add_ge", "table", "zero", "field_base",
                                          "scalar_base", "point_base", "multiply", "square_n"},
                "unknown symbol role")
        require(not set(self.counted).intersection(dict(self.fixed)), "ambiguous loop policy")
        for _, counts in self.fixed:
            require(counts and all(type(n) is int and n > 0 for n in counts),
                    "invalid fixed loop bounds")
        seen = set()
        for sym, tag, sf, base, count in self.alignments:
            require((sym, tag, sf, base) not in seen, "duplicate alignment rule")
            seen.add((sym, tag, sf, base))
            _symbols((sym,))
            require(tag in ("ldp", "ldrPost") and type(sf) is int and sf in (0, 1) and
                    type(base) is int and 0 <= base <= 31 and type(count) is int and count > 0,
                    "invalid alignment rule")

    @classmethod
    def read(cls, path):
        raw = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_unique)
        require(isinstance(raw, dict) and "namespace" in raw and
                set(raw) <= {f.name for f in fields(cls)}, "invalid program fields")
        require(isinstance(raw.get("roles", {}), dict) and isinstance(raw.get("fixed", {}), dict)
                and all(isinstance(counts, list) for counts in raw.get("fixed", {}).values()),
                "invalid symbol or loop map")
        opens = raw.get("law_opens", [])
        require(isinstance(opens, list), "invalid law namespaces")
        raw["law_opens"] = tuple(opens)
        rules = raw.get("alignments", [])
        require(isinstance(rules, list) and all(isinstance(rule, list) and len(rule) == 5 for rule in rules),
                "invalid alignment list")
        for field in ("roots", "result_x0", "counted", "segments", "pairs"):
            raw[field] = _symbols(raw.get(field, []))
        raw["roles"] = tuple(raw.get("roles", {}).items())
        raw["fixed"] = tuple((k, tuple(ns)) for k, ns in raw.get("fixed", {}).items())
        raw["alignments"] = tuple(tuple(rule) for rule in rules)
        return cls(**raw)

    def listing(self, role):
        from .ct0 import _camel_name
        symbol = self.role(role)
        require(symbol, "missing listing role " + role)
        return _camel_name(symbol)

    def role(self, name):
        return dict(self.roles).get(name)

    def is_field(self, symbol):
        return bool(self.field_prefix) and symbol.startswith(self.field_prefix)

    def is_scalar(self, symbol):
        return bool(self.scalar_prefix) and symbol.startswith(self.scalar_prefix)

    def reachable(self, kernel):
        """Walk the linked edges, checking that the registered roots are exactly the entry closure."""
        require(self.entry and self.entry in kernel.rows, "missing program entry")
        seen, todo = set(), [self.entry]
        while todo:
            sym = todo.pop()
            require(sym in kernel.rows, "missing linked listing " + sym)
            if sym not in seen:
                seen.add(sym)
                todo.extend(child for (parent, _), child in kernel.edges.items() if parent == sym)
        require(seen == set(self.roots) | {self.entry}, "entry and registered roots disagree")
        return seen

    @property
    def function(self):
        return self.namespace + "." + self.function_module

    @property
    def result(self):
        return self.function + "." + self.result_module

    @property
    def runtime(self):
        return self.namespace + "." + self.runtime_module

    @property
    def card(self):
        return self.function + "." + self.card_module

    @property
    def kernel(self):
        return self.function + "." + self.kernel_module if self.kernel_module else self.function

    @property
    def gen(self):
        return self.kernel + ".Gen"

    @contextmanager
    def rendering(self):
        """Scope nested Lean fragments to this render, even on rejection."""
        token = _current.set(self)
        try:
            yield self
        finally:
            _current.reset(token)


_current = ContextVar("walk_gen_program", default=None)


def discover(root):
    """Standalone commands may infer the owner only when it is unambiguous."""
    profiles = list((root / "CertiFFI/Programs").glob("*/Checks/walk_inputs.json"))
    require(len(profiles) == 1, "select a program explicitly with --program-inputs")
    path, = profiles
    require(path.resolve() == path and path.is_file(), "invalid owner profile path")
    inputs = Program.read(path)
    require(inputs.namespace == "CertiFFI.Programs." + path.parents[1].name,
            "program namespace differs from owner")
    return inputs


@lru_cache(maxsize=1)
def _default():
    return discover(Path(__file__).resolve().parents[2])


def program():
    return _current.get() or _default()
