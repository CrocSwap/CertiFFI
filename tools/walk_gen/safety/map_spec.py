# SPDX-License-Identifier: Apache-2.0
"""Read headers of element-wise writes: one written array, its sources and scalars.

Every refusal names the clause and the nearest accepted form.
"""
from dataclasses import dataclass
import re

from ..encodings import require
from .typed_spec import _IDENT, _REG, _TYPE, _bits, _headers, declarations

FORM = ("certify L.f (d : woArray T @ x0 length x2) (a : roArray T @ x1 length x2) "
        "returns void disjoint d a frame 0 keeps abi models m")
HEADER = re.compile(rf"(?ms)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\b(?P<rest>.*?)"
                    rf"\bmodels\s+{_IDENT}(?:\.{_IDENT})*\b")
_BINDER = re.compile(
    rf"\(\s*(?P<name>{_IDENT})\s*:\s*(?:(?P<view>woArray|rwArray|roArray)\s+)?(?P<ty>{_TYPE})\s*@\s*"
    rf"(?P<reg>{_REG})(?:\s+(?P<bound>length|endAt)\s+(?P<limit>{_REG}))?\s*\)\s*")
_TAIL = re.compile(rf"returns\s+(?P<ret>void|ptr\s+(?P<ptr>{_IDENT})\s*@\s*(?P<out>{_REG}))\s*"
                   rf"(?P<rel>.*?)\s*frame\s+(?P<frame>[0-9]+)\s+keeps\s+abi\s*", re.S)
_RELATION = re.compile(rf"(?P<kind>disjointOrSame|disjoint)\s+(?P<left>{_IDENT})\s+(?P<right>{_IDENT})\s*")


@dataclass(frozen=True)
class Operand:
    """An argument in header order. Its field in the Lean request is `field`."""
    index: int
    view: str            # wo, rw, ro or scalar
    bits: int
    reg: int
    same: bool = False   # A source that may start exactly at the destination.

    @property
    def size(self):
        return self.bits // 8

    @property
    def field(self):
        return f"v{self.index}" if self.view == "scalar" else f"l{self.index}"


@dataclass(frozen=True)
class Map:
    args: tuple
    bound: int
    end: bool
    returns: bool

    @property
    def dst(self):
        return self.args[0]

    @property
    def sources(self):
        return tuple(a for a in self.args if a.view == "ro")

    @property
    def lists(self):
        """Arrays whose initial contents the model receives."""
        return tuple(a for a in self.args if a.view in ("rw", "ro"))

    @property
    def scalars(self):
        return tuple(a for a in self.args if a.view == "scalar")

    @property
    def size(self):
        return self.dst.bits // 8

    @property
    def shape(self):
        return "Certify.MapShape"

    @property
    def terms(self):
        """The declared interface as constructor applications, for the independent checker."""
        limit = ["Bound.endAt" if self.end else "Bound.length", self.bound]
        args = [["Arg.scalar", a.bits, a.reg] if a.view == "scalar" else
                ["Arg." + a.view, a.bits, a.reg, limit] for a in self.args]
        result = ["Result.ptr", 0, self.dst.reg] if self.returns else ["Result.void"]
        relations = [["Alias.disjointOrSame" if a.same else "Alias.disjoint", 0, a.index]
                     for a in self.sources]
        return ["MapShape.mk", ["list", "Arg", *args], result, ["list", "Alias", *relations], 0]

    @property
    def lean_abi(self):
        def text(x):
            return ("(" + "." + " ".join([x[0].split(".")[1], *map(text, x[1:])]) + ")"
                    if isinstance(x, list) else str(x))
        _, args, result, relations, frame = self.terms
        args, relations = (", ".join(map(text, x[2:])) for x in (args, relations))
        return f"⟨[{args}], {text(result)}, [{relations}], {frame}⟩"


def writes(source):
    """A header that writes an array or returns no value, whatever else it says."""
    m = HEADER.search(_headers(source))
    return bool(m and re.search(r"\b(?:woArray|rwArray)\b|\breturns\s+(?:void|ptr)\b", m["rest"]))


def interfaces(source):
    layout, names = declarations(source)
    require(len(names) == 1, "expected one writable function")
    m = HEADER.search(_headers(source))
    require(m and m["symbol"] == names[0], f"expected {FORM}")
    rest, args = m["rest"].strip(), []
    found = []
    while (b := _BINDER.match(rest)):
        found.append(b)
        rest = rest[b.end():]
    bad = re.match(r"\((?:[^()]|\([^()]*\))*\)", rest)
    require(not bad, f"argument {bad and ' '.join(bad[0].split())}: expected (name : woArray|rwArray|roArray T "
            "@ xN length xM), with endAt xM for a pointer past the end, or (name : T @ xN)")
    require(found, f"expected {FORM}")
    first = found[0]
    require(first["view"] in ("woArray", "rwArray"),
            f"argument {first['name']}: list the written array first, as woArray or rwArray. A function without "
            "one returns a register, not void or ptr")
    require(first["bound"], f"argument {first['name']}: add length xN with the element count")
    named = {}
    for i, b in enumerate(found):
        name, view = b["name"], (b["view"] or "scalar").removesuffix("Array")
        where = f"argument {name}: "
        require(name not in named, where + "duplicate argument name")
        bits = _bits(b["ty"], array=view != "scalar")
        if i and view == "scalar":
            require(not b["bound"], where + "a scalar has no length, write roArray for an array")
        elif i:
            require(view == "ro", where + "only the first array can be written, declare this one roArray")
            require(b["bound"], where + f"add length {first['limit']}")
            require(first["bound"] == "length", where + "endAt is available for a single array only, "
                    "so pass an element count and use length")
            require((b["bound"], b["limit"]) == ("length", first["limit"]), where + f"{b['bound']} {b['limit']}, but "
                    f"all arrays share the bound of {first['name']}, length {first['limit']}")
        named[name] = i
        args.append(Operand(i, view, bits, int(b["reg"][1:])))
    regs = [a.reg for a in args] + [int(first["limit"][1:])]
    require(len(set(regs)) == len(regs) and max(regs) < 8,
            "expected distinct argument registers in x0 through x7")
    t = _TAIL.fullmatch(rest)
    require(t, f"after the arguments: {' '.join(rest.split())!r}. Expected returns void or returns ptr "
            f"{first['name']} @ {first['reg']}, then one disjoint {first['name']} SOURCE per source, "
            "then frame 0 keeps abi")
    require(t["frame"] == "0", f"frame {t['frame']}: expected frame 0")
    returns = t["ret"] != "void"
    require(not returns or (t["ptr"], t["out"]) == (first["name"], first["reg"]),
            f"returns ptr {t['ptr']} @ {t['out']}: expected ptr {first['name']} @ {first['reg']}, the original "
            "destination in its own register, or void")
    rel, seen = t["rel"], {}
    while rel:
        r = _RELATION.match(rel)
        require(r, f"relation {' '.join(rel.split())!r}: expected disjoint {first['name']} SOURCE or "
                f"disjointOrSame {first['name']} SOURCE. The word overlap belongs to the 32-bit form "
                "a[i] += b[i] with rwArray and roArray only")
        left, right = r["left"], r["right"]
        require(left == first["name"] and named.get(right) and args[named[right]].view == "ro",
                f"{r['kind']} {left} {right}: expected the written array {first['name']}, then a roArray")
        require(right not in seen, f"{r['kind']} {left} {right}: a second relation for {right}")
        require(r["kind"] == "disjoint" or args[0].bits == args[named[right]].bits,
                f"unequal element widths require disjoint {left} {right}")
        seen[right] = r["kind"] == "disjointOrSame"
        rel = rel[r.end():]
    order = [name for name, i in named.items() if args[i].view == "ro"]
    for name in order:
        require(name in seen, f"no relation between {first['name']} and {name}: add disjoint {first['name']} {name}, "
                f"or disjointOrSame {first['name']} {name} if a caller may pass the same pointer twice")
    require(list(seen) == order, "list the relations in the order of the sources")
    args = [Operand(a.index, a.view, a.bits, a.reg, seen.get(b["name"], False)) for a, b in zip(args, found)]
    require(len(order) <= 2, f"argument {order[-1] if order else ''}: a third source, expected at most two")
    return layout, {names[0]: Map(tuple(args), int(first["limit"][1:]), first["bound"] == "endAt", returns)}
