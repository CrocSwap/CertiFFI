# SPDX-License-Identifier: Apache-2.0
"""Read the header of a search over one or two read-only arrays.

The form has no loop clause. The remaining value goal has no invariant.
Lean checks the registers, bounds and types again against the generated Spec.
"""
from dataclasses import dataclass
import re

from ..encodings import require
from .typed_spec import _IDENT, _REG, _TYPE, _bits, _headers, declarations


_ARRAY = (rf"\(\s*({_IDENT})\s*:\s*roArray\s+({_TYPE})\s*@\s*({_REG})\s+"
          rf"(length|endAt|sameLength)\s+({_IDENT})\s*\)\s*")
_SCALAR = rf"\(\s*({_IDENT})\s*:\s*({_TYPE})\s*@\s*({_REG})\s*\)\s*"
_HEADER = re.compile(
    rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\s*"
    rf"(?P<arrays>(?:{_ARRAY})+)(?P<scalars>(?:{_SCALAR})*)"
    rf"returns\s+(?:ptr\s+(?P<ptr>{_IDENT})\s*@\s*(?P<at>{_REG})(?P<null>\s+or\s+null\b)?"
    rf"|(?:(?P<ret>{_IDENT})\s*@\s*)?(?P<result>{_REG}))"
    rf"\s+frame\s+(?P<frame>[0-9]+)\s+keeps\s+abi\s+models\s+{_IDENT}(?:\.{_IDENT})*\b")


@dataclass(frozen=True)
class Array:
    name: str
    width: int  # bytes per element
    reg: int


@dataclass(frozen=True)
class Scalar:
    name: str
    bits: int
    reg: int


@dataclass(frozen=True)
class Search:
    """Declared intent. Registers, widths and bounds are proved, not assumed."""
    arrays: tuple
    scalars: tuple
    bound: int
    end: bool
    same: bool  # second bound written as sameLength
    result: int
    result_bits: int
    pointer: int | None = None  # array whose element address is returned
    null: bool = False          # zero instead of the end if nothing is found

    @property
    def shape(self):
        return "Certify.ExitShape"

    @property
    def inputs(self):
        regs = {a.reg: f"p{i}" for i, a in enumerate(self.arrays)}
        regs[self.bound] = "limit" if self.end else "n"
        regs.update({k.reg: f"k{i}" for i, k in enumerate(self.scalars)})
        return regs

    @property
    def lean_abi(self):
        kind = "endAt" if self.end else "length"
        args = [f".array {self.arrays[0].reg} (.{kind} {self.bound})"]
        if len(self.arrays) == 2:
            other = ".sameLength 0" if self.same else f".length {self.bound}"
            args.append(f".array {self.arrays[1].reg} ({other})")
        args += [f".scalar {k.reg}" for k in self.scalars]
        result = f".value {self.result}"
        if self.pointer is not None:
            result = f".pointer{'OrNull' if self.null else ''} {self.pointer} {self.result}"
        return f"⟨[{', '.join(args)}], {result}, 0⟩"

    @property
    def declared(self):
        """The same interface as constructors, for the acceptance step to state on its own."""
        bound = ["ExitBound.endAt" if self.end else "ExitBound.length", self.bound]
        other = ["ExitBound.sameLength", 0] if self.same else bound
        args = [["ExitArg.array", a.reg, b] for a, b in zip(self.arrays, (bound, other))]
        args += [["ExitArg.scalar", k.reg] for k in self.scalars]
        result = ["ExitResult.value", self.result]
        if self.pointer is not None:
            kind = "pointerOrNull" if self.null else "pointer"
            result = [f"ExitResult.{kind}", self.pointer, self.result]
        return ["ExitShape.mk", ["list", "ExitArg", *args], result, 0]

    @property
    def range(self):
        if self.pointer is None:
            return f"BitVec {self.result_bits}"
        return "Option Nat" if self.null else "Nat"

    def inside(self, position, length):
        """The model's position lies in the array. The end is one behind the last element."""
        return f"(∀ i, {position} = some i → i < {length})" if self.null else f"{position} ≤ {length}"

    @property
    def lists(self):
        return ("xs", "ys")[:len(self.arrays)]

    @property
    def scope(self):
        return "(dataScope s xs)"  # both arrays have as many elements as xs

    @property
    def names(self):
        return tuple(x.name for x in (*self.arrays, *self.scalars))

    @property
    def domain(self):
        parts = [f"List (BitVec {8 * a.width})" for a in self.arrays]
        parts += [f"BitVec {k.bits}" for k in self.scalars]
        return " → ".join([*parts, self.range])


def tactic(search, model):
    """Compare the two list functions directly, then by recursion on the elements."""
    ex = "CertiFFI.Card.Entry.CallSafety.Exit"
    step = (f"{model}, {ex}.first{'2' if len(search.arrays) == 2 else ''}, List.findIdx_cons, "
            f"{ex}.ofDiff, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, "
            "BitVec.lt_def, BitVec.le_def")
    whole = (f"{model}, List.findIdx?_eq_guard_findIdx_lt, List.idxOf, Option.guard, "
             "BitVec.add_comm, BitVec.xor_comm")
    nil = f"first | rfl | (simp [{step}]; done)"
    cons = f"""first
          | (simp_all [{step}]; done)
          | (simp_all [{step}] <;> grind)
          | (simp_all [{step}] <;> split <;> simp_all <;> grind)"""
    if len(search.arrays) == 2:
        a, b = (x.name for x in search.arrays)
        induct = f"""(induction {a} generalizing {b} with
         | nil => cases {b} with
           | nil => {nil}
           | cons _ _ => cases same
         | cons _ _ ih => cases {b} with
           | nil => cases same
           | cons _ _ =>
             have same := Nat.succ.inj same
             have ih := ih _ same
             {cons.replace(chr(10), chr(10) + "   ")})"""
    else:
        a, = (x.name for x in search.arrays)
        induct = f"""(induction {a} with
         | nil => {nil}
         | cons _ _ ih =>
          {cons})"""
    # The last alternative leaves the original equation for the author to read.
    return f"""
    by
      first
      | rfl
      | {induct}
      | (simp [{whole}]; done)
      | (simp [{whole}] <;> grind)
      | skip
"""


def matches(source):
    """An array header that goes straight to models, with no loop clause."""
    return bool(_HEADER.search(_headers(source)))


def interfaces(source):
    layout, names = declarations(source)
    require(len(names) == 1, "expected one search function")
    m = _HEADER.search(_headers(source))
    require(m and m["symbol"] == names[0], "expected roArray arguments, then scalars, returns and models")
    rows = re.findall(_ARRAY, m["arrays"])
    require(len(rows) <= 2, "at most two arrays are supported")
    require(m["frame"] == "0", "expected frame 0")
    require(m["ret"] in (None, "U32", "I32"), "expected returns xN, U32 @ xN or I32 @ xN")
    pointer = None
    if m["ptr"]:
        lists = [row[0] for row in rows]
        require(m["ptr"] in lists, "expected the name of an array argument after ptr")
        pointer = lists.index(m["ptr"])
    arrays = tuple(Array(name, _bits(ty, array=True) // 8, int(reg[1:]))
                   for name, ty, reg, _, _ in rows)
    scalars = tuple(Scalar(name, _bits(ty), int(reg[1:]))
                    for name, ty, reg in re.findall(_SCALAR, m["scalars"]))
    _, _, _, kind, bound = rows[0]
    require(kind in ("length", "endAt"), "the first array needs length or endAt")
    require(re.fullmatch(_REG, bound), "expected a register after length or endAt")
    same = False
    if len(rows) == 2:
        _, _, _, other, link = rows[1]
        same = other == "sameLength"
        require(link == rows[0][0] if same else other == kind == "length" and link == bound,
                "two arrays need one shared length register, or sameLength and the first array's name")
    result = Search(arrays, scalars, int(bound[1:]), kind == "endAt", same,
                    int((m["at"] or m["result"])[1:]), 32 if m["ret"] else 64,
                    pointer, bool(m["null"]))
    require(len(set(result.names)) == len(result.names), "duplicate argument name")
    reserved = {"same"} & set(result.names)
    regs = [a.reg for a in arrays] + [result.bound] + [k.reg for k in scalars]
    require(not reserved, f"rename the argument {', '.join(sorted(reserved))}")
    require(len(set(regs)) == len(regs) and max(regs) < 8 and result.result < 8,
            "expected distinct argument registers and a result in X0 through X7")
    return layout, {names[0]: result}
