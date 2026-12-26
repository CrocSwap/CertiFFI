# SPDX-License-Identifier: Apache-2.0
"""Concrete runs of a certified search: empty input, an early exit and a full scan."""
import re

from ..encodings import require
from .exit_fold import _lambda, _outer
from .exit_value import N, Joined
from .linked import _ident
from .witnesses import VA_LIMIT, _image


class Bits:
    """Fixed-width arithmetic for the small language of generated exit tests."""

    def __init__(self, value, width):
        self.width, self.value = width, value % (1 << width)

    def _same(self, other, value):
        require(self.width == other.width, "mixed widths in the exit test")
        return Bits(value, self.width)

    def __add__(self, b):
        return self._same(b, self.value + b.value)

    def __sub__(self, b):
        return self._same(b, self.value - b.value)

    def __mul__(self, b):
        return self._same(b, self.value * b.value)

    def __and__(self, b):
        return self._same(b, self.value & b.value)

    def __or__(self, b):
        return self._same(b, self.value | b.value)

    def __xor__(self, b):
        return self._same(b, self.value ^ b.value)

    def __invert__(self):
        return Bits(~self.value, self.width)

    def __lshift__(self, n):
        return Bits(self.value << n, self.width)

    def __rshift__(self, n):
        return Bits(self.value >> n, self.width)

    def __eq__(self, b):
        return self._same(b, 0) is not None and self.value == b.value

    def __ne__(self, b):
        return not self == b

    def __lt__(self, b):
        return self._same(b, 0) is not None and self.value < b.value

    def __le__(self, b):
        return self._same(b, 0) is not None and self.value <= b.value

    __hash__ = None

    def signed(self):
        return self.value - (self.value >> self.width - 1 << self.width)


class _Resize:
    """`BitVec.setWidth w e` written as an operator that binds tighter than the rest."""

    def __init__(self, width):
        self.width = width

    def __pow__(self, x):
        return Bits(x.value, self.width)


class _Extend:
    """`BitVec.signExtend w e`, in the same way."""

    def __init__(self, width):
        self.width = width

    def __pow__(self, x):
        sign = x.value >> (x.width - 1) & 1
        return Bits(x.value - (sign << x.width), self.width)


def _group(text, start):
    """End of the term that begins at `start`: one word, one group, or a word with its group."""
    j = re.compile(r"[\w#.]*").match(text, start).end()
    if j < len(text) and text[j] == "(":
        depth = 0
        for j in range(j, len(text)):
            depth += (text[j] == "(") - (text[j] == ")")
            if not depth:
                return j + 1
        require(False, "no concrete example for this exit test")
    require(j > start, "no concrete example for this exit test")
    return j


def _calls(text):
    """`BitVec.slt a b` as `slt(a, b)`; also `sle` and `getLsbD`."""
    while m := re.search(r"BitVec\.(slt|sle|getLsbD) ", text):
        a = _group(text, m.end())
        require(text[a:a + 1] == " ", "no concrete example for this exit test")
        b = _group(text, a + 1)
        text = f"{text[:m.start()]}{m[1]}({text[m.end():a]}, {text[a + 1:b]}){text[b:]}"
    return text


def _choices(text):
    """`(if c then a else b)`, the value of a conditional select, as Python writes it."""
    while (start := text.rfind("(if ")) >= 0:
        # The last one has no other choice inside, so its two words are the next ones.
        end = _group(text, start)
        parts = re.fullmatch(r"\(if (.*) then (.*) else (.*)\)", text[start:end])
        require(parts, "no concrete example for this exit test")
        c, a, b = parts.groups()
        # Marked words, so that an outer choice does not take them for its own.
        text = f"{text[:start]}(({a}) IF {c} ELSE ({b})){text[end:]}"
    return text.replace(" IF ", " if ").replace(" ELSE ", " else ")


_NAMES = {"Bits": Bits, "Resize": _Resize, "Extend": _Extend, "decide": bool,
          "slt": lambda a, b: a._same(b, 0) is not None and a.signed() < b.signed(),
          "sle": lambda a, b: a._same(b, 0) is not None and a.signed() <= b.signed(),
          "getLsbD": lambda a, k: bool(a.value >> k & 1), "__builtins__": {}}


def _evaluator(plan):
    """Evaluate the exit test on candidate inputs. Lean decides the chosen cases again."""
    def translate(text):
        text = _lambda(plan, text, {})
        text = re.sub(r"\((\d+) : Nat\)", r"\1", text)
        text = _choices(_calls(text))
        text = re.sub(r"BitVec\.setWidth (\d+) ", r"Resize(\1)**", text)
        text = re.sub(r"BitVec\.signExtend (\d+) ", r"Extend(\1)**", text)
        text = re.sub(r"(\d+)#(\d+)", r"Bits(\1,\2)", text)
        for old, new in (("&&&", "&"), ("|||", "|"), ("^^^", "^"), ("~~~", "~"),
                         ("<<<", "<<"), (">>>", ">>"), ("≤", "<="), ("(!", "(not ")):
            text = text.replace(old, new)
        words = set(re.findall(r"[^\W\d]\w*", text))
        require(re.fullmatch(r"[\w\s()&|^~<>=!+*,-]*", text) and
                all(w in _NAMES or w in ("if", "else", "not") or re.fullmatch(r"x|y|k\d+", w) for w in words),
                "no concrete example for this exit test")
        return compile(text, "exit test", "eval")
    return _decide(plan.hit, translate)


def _decide(test, translate):
    if isinstance(test, Joined):
        a, b = _decide(test.left, translate), _decide(test.right, translate)
        return ((lambda values: a(values) and b(values)) if test.op == "&&" else
                (lambda values: a(values) or b(values)))
    left = translate(test.left)
    right = None if test.rel in ("bit", "nobit") else translate(test.right)
    if test.rel in ("bit", "nobit"):
        k = int(test.right)
        return lambda values: (eval(left, dict(values, **_NAMES))
                               .value >> k & 1) == (test.rel == "bit")
    if test.rel in ("slt", "sle"):
        def order(a, b):
            a, b = ((v ^ 1 << z.width - 1) for v, z in ((a.value, a), (b.value, b)))
            return a < b or test.rel == "sle" and a == b
        return lambda values: order(*(eval(side, dict(values, **_NAMES))
                                      for side in (left, right)))
    compare = {"eq": int.__eq__, "ne": int.__ne__, "le": int.__le__, "lt": int.__lt__}[test.rel]

    def hit(values):
        env = dict(values, **_NAMES)
        return compare(eval(left, env).value, eval(right, env).value)
    return hit


def _scalars(plan):
    """Choices of the scalar arguments, the usual one first. The others are tried only if it gives no example."""
    widths = [a.bits for a in plan.search.scalars]
    yield [128 + j for j in range(len(widths))]
    texts = " ".join(t.left + t.right for t in plan.hit.leaves)
    values = list(dict.fromkeys([0, 1, 7, -1, -2, -8, *map(int, re.findall(r"(\d+)#", texts))]))[:12]
    if widths:
        for step in range(len(values)):
            for start in range(len(values)):
                yield [values[(start + step * j) % len(values)] % (1 << w) for j, w in enumerate(widths)]


def _examples(plan):
    """One element that continues and one that leaves, for fixed scalar arguments."""
    tried = []
    for keys in _scalars(plan):
        found = _pair(plan, keys, wide=bool(tried))
        if set(found) == {True, False}:
            return keys, found[False], found[True]
        tried.append(keys)
    named = sorted({v for keys in tried for v in keys})
    require(False, "the tool tried some inputs and did not find both an example where the loop leaves early and one where "
            "it goes on. Such inputs can still exist. This is a limit of the tool, not a fault found in your function." +
            (f" Values tried for the scalar arguments (shown as unsigned numbers): {', '.join(map(str, named))}." if named else ""))


def _pair(plan, keys, wide):
    """The first element that continues and the first that leaves, as far as there are any among the ones tried."""
    s = plan.search
    hit = _evaluator(plan)
    texts = " ".join(t.left + t.right for t in plan.hit.leaves)
    seeds = {7, 0, 1, 9, 127, 255} | set(keys) | {k + 1 for k in keys}
    for c in map(int, re.findall(r"(\d+)#", texts)):
        seeds |= {c, c + 1, max(c - 1, 0)}
    seeds |= {1 << (8 * a.width - 1) for a in s.arrays}
    if wide:
        # A negative argument, cut to the width of an element.
        seeds |= {(k + d) % (1 << 8 * a.width) for k in keys for d in (-1, 0, 1) for a in s.arrays}
    choices = [[v for v in sorted(seeds, key=lambda v: (v != 7, v)) if v < 1 << (8 * a.width)]
               for a in s.arrays]
    scalars = {f"k{j}": Bits(k, a.bits) for j, (k, a) in enumerate(zip(keys, s.scalars))}
    found = {}
    pairs = ([(x,) for x in choices[0]] if len(choices) == 1 else
             [(x, y) for x in choices[0] for y in choices[1]])
    for item in pairs:
        values = {v: Bits(z, 8 * a.width) for v, z, a in zip("xy", item, s.arrays)}
        found.setdefault(bool(hit({**scalars, **values})), item)
    return found


def _locations(sites):
    """A data page and a return address outside the pages of the text."""
    busy = {pc // 4096 for pc in sites}
    free = [i * 4096 for i in range(1, len(busy) + 3) if i not in busy][:2]
    require(len(free) == 2 and free[-1] < VA_LIMIT, "no free page in the 48-bit witness address space")
    return free


def _cost(plan, n, j):
    """The number of steps computed outside Lean, to be confirmed by evaluation."""
    path = {k: w.path.cost for k, w in plan.walks.items()}
    end = path["stop"] if j < n else path["last"]
    if plan.headed:
        return path["enter"] + j * path["back"] + end
    return path["skip"] if not n else path["enter"] + min(j, n - 1) * path["back"] + end


def _cells(plan, items, data):
    """Bytes of the arrays of one case, each array in its own part of the data page."""
    cells = []
    for k, a in enumerate(plan.search.arrays):
        for i, item in enumerate(items):
            cells += [(data + 256 * k + i * a.width + b, item[k] >> (8 * b) & 255)
                      for b in range(a.width)]
    return cells


def _case(plan, fn, cert, name, items, first, keys, data):
    s = plan.search
    n = len(items)
    lists = [[item[k] for item in items] for k in range(len(s.arrays))]
    at = [data + 256 * k for k in range(len(s.arrays))]
    regs = "(Vector.replicate 31 0)"
    for k, a in enumerate(s.arrays):
        regs = f"({regs}.setIfInBounds {a.reg} {at[k]})"
    bound = at[0] + s.arrays[0].width * n if s.end else n
    regs = f"({regs}.setIfInBounds {s.bound} {bound})"
    for a, v in zip(s.scalars, keys):
        # High bits of a narrow argument stay arbitrary. Show a nonzero choice.
        regs = f"({regs}.setIfInBounds {a.reg} {v if a.bits == 64 else (1 << 63) + v})"
    values = " ".join(f"[{', '.join(map(str, xs))}]" for xs in lists)
    scalars = "".join(f" {v}" for v in keys)
    fields = ["rfl", *(["rfl"] if len(s.arrays) == 2 else [])]
    reads = []
    for k, a in enumerate(s.arrays):
        fields += [f"by change {at[k]} + {a.width} * {n} ≤ 2^55; decide", "rfl", "?_"]
        if not n:
            reads.append("  · intro i hi; cases hi")
            continue
        cases = " | ".join(["rfl"] * n)
        split = " ∨ ".join(f"i = {i}" for i in range(n))
        lines = [f"  · intro i hi", f"    obtain {cases} : {split} := by change i < {n} at hi; omega"]
        for i, v in enumerate(lists[k]):
            lines.append(f"    · exact Platform.Linked.readElement (d := args) mapping {fn.pc} "
                         f"{at[k] + i * a.width} {a.width} {v} rfl\n"
                         "        (by decide +kernel) (by decide +kernel)")
        reads.append("\n".join(lines))
    apply = values + scalars
    scope = f"(dataScope start {values.split('] ')[0] + (']' if len(lists) == 2 else '')})"
    inside = f" ∧ {s.inside(f'model {apply}', n)}" if s.pointer is not None else ""
    return f"""namespace {name}Case

abbrev args : SynCore.Input := ⟨page, {regs}.setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

theorem input : Input start {values} := by
  refine ⟨{', '.join(fields)}⟩
{chr(10).join(reads)}

/-- The number of machine steps for this input, including the return. -/
theorem counted : steps {apply} = {_cost(plan, n, first)} := by decide +kernel

def Result {{model : {s.domain}}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine {_cost(plan, n, first)} start dst ∧
    Recorded accessPlan machine {scope} {_cost(plan, n, first)} start dst ∧
    dst.regs._PC = machine.ret ∧ Done start (model {apply}) dst{inside}

theorem concrete_run {{model : {s.domain}}} (h : Spec image abi model) : Result h := by
  have proved := h.2 accessPlan machine start {values} loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered input (by decide +kernel) rfl
  have same : steps {' '.join([values, *(f'(key{j} start)' for j in range(len(keys)))])} = {_cost(plan, n, first)} := counted
  rw [same] at proved
  exact proved

theorem witnessed : Result {cert} := concrete_run {cert}

end {name}Case
"""


KINDS = ("empty", "early", "full")


def emit(fn, plan, namespace, layout, *, author_namespace=""):
    for component in (*namespace.split("."), layout, fn.name, *filter(None, author_namespace.split("."))):
        _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    cert = f"_root_.{owner}.{fn.name}.certified"
    sites, chunks = _image({fn.name: fn})
    data, stop = _locations(sites)
    keys, miss, hit = _examples(plan)
    inputs = {"empty": ([], 0), "early": ([miss, hit, miss], 1), "full": ([miss, miss], 2)}
    # One page serves all cases, so the address translation is checked once.
    place = {name: data + 1024 * j for j, name in enumerate(KINDS)}
    page = "\n".join(f"  if i = {pos} then {v} else" for name in KINDS
                     for pos, v in _cells(plan, inputs[name][0], place[name]) if v)
    cases = "\n".join(_case(plan, fn, cert, name, *inputs[name], keys, place[name]) for name in KINDS)
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j/4]?.getD 0).extractLsb' (8 * (j%4)) 8

def page (i : Nat) : BitVec 8 :=
{chunks}
{page}
  0

def sites : List Nat := {sites}

def mapping := Platform.Linked.mapping sites {data}
abbrev stopPC := {stop:#x}#64
abbrev machine := Platform.Linked.imageEnv page sites stopPC

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel

namespace {fn.name}
open _root_.{namespace}.{layout}.{fn.name}

theorem loadedHere : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := stopPC)
    (by decide +kernel))

{cases}
end {fn.name}
end {namespace}.Concrete
"""
