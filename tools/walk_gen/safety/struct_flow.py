# SPDX-License-Identifier: Apache-2.0
"""Values, step counts and proofs for functions that read structs through pointers, without a loop.

A pointer with `or null` is 0, or the struct is there. Each combination is proved by itself, as a scalar
function (scalar_flow.py) whose loads give fields. In one combination every test of a pointer is decided, so
the blocks behind the other side are left out: they may load through a pointer that is 0.
"""
from dataclasses import dataclass, replace
from itertools import product
import re
from textwrap import indent

from . import scalar_blocks as blocks
from .compose import Gap, Program, check_rows, step_at
from .loop_memory import SIGNED
from .scalar import definition, shorten
from .scalar_flow import LIMIT, Flow, _Long
from .typed_spec import preserve_from, project

_LOGIC = ("ne_eq, not_false_eq_true, not_true_eq_false, true_or, or_true, false_or, or_false, "
          "true_and, and_true, false_and, and_false")


def program(rows, inputs):
    """The recorded parts, also of code without a branch."""
    rows = tuple(rows)
    if blocks.branched(rows):
        return blocks.program(rows, inputs)
    check_rows(rows)
    nodes = blocks.order(rows)
    parts = tuple(s for node in nodes for s in blocks.segments(node))
    steps = {i: step_at(i, row, [s for s in parts if i in s.words]) for i, row in enumerate(rows)}
    blocks._bound(nodes, steps, inputs, parts)
    nodes = tuple(replace(node, steps=tuple(steps[i] for i in node.words)) for node in nodes)
    return Program(rows, None, nodes, parts, {}, frozenset().union(*(s.writes for s in steps.values())),
                   (len(rows) - 1,), inputs)


def span(low, size):
    return f"byte {low}" if size == 1 else f"bytes {low} to {low + size - 1}"


@dataclass(frozen=True)
class Case:
    """One combination: which structs are there. Stands in for the interface of a scalar function."""
    interface: object
    present: tuple

    @property
    def name(self):
        return "case" + "".join("1" if there else "0" for there in self.present)

    @property
    def scalar_inputs(self):
        a = self.interface
        pointers = {p.reg: f"(s.regs.gpr[{p.reg}])" if there else "0#64"
                    for p, there in zip(a.structs, self.present, strict=True)}
        return pointers | {n.reg: a.scalar_inputs[n.reg] for n in a.numbers}

    @property
    def input_bits(self):
        return tuple(n.bits for n in self.interface.numbers) or (64,)

    @property
    def result(self):
        return self.interface.result

    @property
    def result_bits(self):
        return self.interface.result_bits

    def contents(self, outer=False):
        """The model's arguments for the structs. outer: as an Option, where the header allows 0."""
        return ["none" if not there else f"(some t{k})" if outer and p.null else f"t{k}"
                for k, (p, there) in enumerate(zip(self.interface.structs, self.present, strict=True))]

    @property
    def scope(self):
        """The bytes of the structs, and that each struct lies in them, as Lean text."""
        there = [k for k, there in enumerate(self.present) if there]
        binders = "".join(f" {{t{k} : Contents{k}}}" for k in there)
        inside = "\n".join(
            f"""theorem inside{k} {{s : State}}{binders} (p : BitVec 64)
    (h : Claim.bytes (Claim.arg 64 s struct{k}.reg) struct{k}.size p) : {Structs.scope_text(self)} p :=
  ⟨_, {'.tail _ (' * k}.head _{')' * k}, h⟩
""" for k in there)
        return f"""abbrev scope (s : State){"".join(f" (t{k} : Contents{k})" for k in there)} : BitVec 64 → Prop :=
  Claim.InAreas (Claim.areas s blocks {self.supplied})

{inside}"""

    @property
    def supplied(self):
        return "(" + ", ".join([*(x.strip("()") for x in self.contents(True)), "()"]) + ")"


class Loads:
    """The loads of one block, and what is known of the pointers."""
    def __init__(self, case, origin=lambda word, reg: (), memory=None):
        """memory: the name of the proof that the memory is as at the start, if Lean does not see it by itself."""
        self.case, self.origin, self.memory = case, origin, memory
        self.texts, self.data = [], []
        self.pointers = {f"(s.regs.gpr[{p.reg}])": k for k, p in enumerate(case.interface.structs) if case.present[k]}
        self.missing = [p for p, there in zip(case.interface.structs, case.present, strict=True) if not there]

    def loaded(self, k):
        return "".join(self.texts[:k])

    def pointer(self, text):
        return text in self.pointers

    def named(self, text):
        found = [k for p, k in self.pointers.items() if p in text]
        return [self.case.interface.structs[k].name for k in found]

    # Conditions.

    def settle(self, word, row, prop):
        """The condition without the tests of pointers, and the facts that remove them."""
        structs, used = self.case.interface.structs, set()

        def visit(text):
            parts = _split(text)
            if parts:
                op, a, b = parts
                a, b = visit(a), visit(b)
                zero, one = ("False", "True") if op == "∧" else ("True", "False")
                if zero in (a, b):
                    return zero
                return b if a == one else a if b == one else f"({a}) {op} ({b})"
            for pointer, k in self.pointers.items():
                for op, value in (("=", "False"), ("≠", "True")):
                    if text == f"{pointer} {op} 0#64" or text == f"{pointer} {op} 0":
                        if not structs[k].null:
                            p = structs[k]
                            raise Gap(word, row.tag, "struct", f"the code tests whether {p.name} is 0, but the certify line does "
                                      f"not allow 0. Write ({p.name} : roStruct {p.struct.name} @ x{p.reg} or null); the "
                                      f"model then gets an Option {p.struct.name}")
                        used.add(f"eq_false given{k}.some")
                        return value
            if self.missing and re.fullmatch(r"0#64 (=|≠) 0(#64)?", text):
                used.add("eq_self")
                return "True" if "=" in text else "False"
            names = self.named(text)
            if len(names) > 1:
                raise Gap(word, row.tag, "struct", f"the code compares the addresses {names[0]} and {names[1]}. Your program "
                          "can be right, but this is not supported yet. If the comparison of the addresses is only a "
                          "shortcut before comparing the fields, you can remove it")
            if names:
                raise Gap(word, row.tag, "struct", self._computes(names))
            return text
        return visit(prop), sorted(used)

    def seen(self, prop, short, used):
        """A proof that both conditions are the same proposition."""
        facts = []
        for fact in used:
            if fact == "eq_self":
                facts.append("eq_self")
                continue
            k = int(re.search(r"\d+", fact)[0])
            reg = self.case.interface.structs[k].reg
            facts.append(f"(show ((s.regs.gpr[{reg}]) = 0#64) = False from {fact})")
        return f"(show ({prop}) = ({short}) by simp only [{', '.join(facts)}, {_LOGIC}])"

    def settled(self, word, row, reading):
        """An instruction that selects by a condition reads the shorter one."""
        short, used = self.settle(word, row, reading.prop)
        if not used:
            return reading
        same = self.seen(reading.prop, short, used)
        return replace(reading, prop=short, expr=reading.expr.replace(f"if {reading.prop} then", f"if {short} then"),
                       proof=f"({reading.proof}).trans (decide_eq_decide.mpr (iff_of_eq {same}))")

    @staticmethod
    def _computes(names):
        what = "address " + names[0] if len(names) == 1 else "addresses " + " and ".join(names)
        return (f"the code computes with the {what}. This is not supported yet: a struct pointer can only be compared "
                "with 0 or copied, and a load can add a constant to it. The test !a && !b in C and == on Option<&T> in Rust give "
                "such code")

    @staticmethod
    def _far(what):
        """A field that the load instruction cannot reach by itself."""
        return (f"{what}. This is not supported yet: the load itself must contain the place. A load of 8 bytes can do that up "
                "to byte 32760 of the struct, of 4 bytes up to 16380, of 2 bytes up to 8190, of 1 byte up to 4095. Compilers "
                "give such code for a field that is further away")

    def computed(self, word, row, text, values):
        names = [] if self.pointer(text) else self.named(text)
        if names and row.tag in ("csel", "csinc", "csinv", "csneg"):
            choice = (f"one of the pointers {names[0]} and {names[1]} (in C: ... ? {names[0]} : {names[1]})" if len(names) == 2
                      else f"the pointer {' or '.join(names)} or another value")
            raise Gap(word, row.tag, "struct", f"the compiler first selects {choice} and goes on with the selected address. "
                      "This is not supported yet. Your C code can be right: compilers also do this for a choice between two "
                      "fields, such as q ? q->x : r->x. Another compiler may use a branch, which is supported")
        if len(names) == 1 and row.tag == "addImm":
            amount, shift = row.fields[-2:]
            raise Gap(word, row.tag, "struct", self._far(f"the code first adds {amount << 12 * shift} to the address {names[0]}"))
        if len(names) == 1 and row.tag in ("addShift", "addExtend"):
            rm, rn = row.fields[2 if row.tag == "addShift" else 1], row.fields[-2]
            other = rm if self.pointer(values.get(rn, "")) else rn
            if not self.named(values.get(other, "")):
                raise Gap(word, row.tag, "struct", f"the address depends on x{other}. Only fixed places in a struct are supported")
        if names:
            raise Gap(word, row.tag, "struct", self._computes(names))

    # Loads.

    def _place(self, word, row, step, values):
        """Pointer, offset and width of a load, or the reason why it is not supported."""
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        rn, size, lanes, off, wb = step.access
        if row.tag.startswith("st"):
            text = values.get(rn, "")
            if text not in self.pointers:
                raise gap("the code writes to memory. roStruct allows only reading")
            p = self.case.interface.structs[self.pointers[text]]
            where = "" if off is None else f" {span(off, size * len(_lanes(lanes)))} of {p.name}"
            raise gap(f"the code writes{where}. roStruct allows only reading. Structs that are written are not supported yet")
        text = values.get(rn, "")
        if self.missing and text == "0#64":
            names = [self.case.interface.structs[k].name for k in self.origin(word, rn)]
            raise gap(f"{' or '.join(names)} can be 0 here, and the code loads from it. Remove \"or null\" if the caller must "
                      "not pass 0" if names else "the address is 0 here, and the code loads from it")
        if text not in self.pointers:
            field = re.search(r"\bt(\d+)((?:\.2)*)\.1\[", text)
            if field:
                p = self.case.interface.structs[int(field[1])]
                name = p.struct.fields[field[2].count("2")].name
                raise gap(f"the address comes from field {name} of {p.name}. Following a pointer that is stored in memory is "
                          "not supported yet")
            raise gap("the address is not a struct pointer of the certify line plus a constant")
        k = self.pointers[text]
        p = self.case.interface.structs[k]
        if off is None:
            index = row.fields[-5]
            if re.fullmatch(r"\(?\d+#64\)?", values.get(index, "")):
                raise gap(self._far(f"the code takes the place in {p.name} from x{index}, which holds a constant"))
            raise gap(f"the address depends on x{index}. Only fixed places in a struct are supported")
        if wb is not None:
            raise gap(f"the load also moves the pointer {p.name}. This is not supported yet")
        whole = size * len(_lanes(lanes))
        what = f"the code loads {span(off, whole)} of {p.name}"
        t = p.struct
        if off < 0:
            raise gap(f"{what}, before the struct begins. Only bytes of the struct may be read")
        if off + whole > t.size:
            raise gap(f"{what}, but {t.name} has only {t.size} bytes (0 to {t.size - 1}). If {t.size} is the size in your "
                      "source, the code reads outside the struct. Do not make the size larger to get a pass: the caller "
                      "would then have to supply memory that your type does not have")
        return k, p, off, size, _lanes(lanes), what

    def _element(self, word, row, p, low, size, what):
        """The field, its number of an element and the first byte in it, for one register."""
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        t = p.struct
        covered = {}
        for m, f in enumerate(t.fields):
            for e in range(f.count):
                for byte in range(f.offset + f.size * e, f.offset + f.size * (e + 1)):
                    covered[byte] = m, e
        bare = [b for b in range(low, low + size) if b not in covered]
        if bare:
            first = bare[0]
            last = first
            while last + 1 in bare:
                last += 1
            verb = "is" if first == last else "are"
            raise gap(f"{what}. {span(first, last - first + 1).capitalize()} {verb} in no field of {t.name}. If your source has "
                      "fields there, declare them. A load that includes padding is not supported")
        met = list(dict.fromkeys(covered[b] for b in range(low, low + size)))
        if len(met) > 1:
            names = list(dict.fromkeys(t.fields[m].name for m, _ in met))
            which = (f"several elements of {names[0]}" if len(names) == 1 else
                     f"the fields {', '.join(names[:-1])} and {names[-1]}")
            raise gap(f"one register receives {span(low, size)} of {p.name}, which are {which}. This is not supported yet: each "
                      "register must receive one field or a part of one. Rust's == on a struct often gives such code")
        if low % size or t.align % size:
            raise gap(f"the code loads {size} bytes of {p.name} at an address that need not be a multiple of {size}, because "
                      f"{t.name} has align {t.align}. This is not supported yet. If your source type has alignment {size} or "
                      "more, correct align")
        m, e = met[0]
        f = t.fields[m]
        if row.tag in SIGNED:
            raise gap(f"the code loads field {f.name} of {p.name} and extends its sign. This is not supported yet for structs. "
                      "A signed field that is loaded without extension can be used")
        return m, e, low - f.offset - f.size * e

    def load(self, i, word, row, step, values, snap, g, base):
        """Permission and value of one load, and the registers that it sets."""
        k, p, off, size, lanes, what = self._place(word, row, step, values)
        self.texts += [""] * (i + 1 - len(self.texts))
        pre, reg = snap(i), f"s.regs.gpr[{p.reg}]"
        names, views, lines, loaded = [], [], [], []
        for j, rt in enumerate(lanes):
            low = off + size * j
            m, e, inner = self._element(word, row, p, low, size, what)
            f = p.struct.fields[m]
            at = ".2" * m + ".1"
            value = f"(t{k}{at}[{e}])"
            view = f"given{k}.holds{at} {e} (by decide)"
            if size != f.size:
                view = f"Claim.part (off := {f.offset + f.size * e}) (size := {f.size}) ({view}) {inner} {size} (by decide)"
                value = f"({value}.extractLsb' {8 * inner} {8 * size})"
            views.append(f"field{word}_{j}")
            lines += [f"have field{word}_{j} : Versions.wordView (Claim.memory s) ({reg} + BitVec.ofNat 64 {low}) {size}",
                      f"    {value} := {view}"]
            names.append(value)
            loaded.append((rt, value if size == 8 else f"(BitVec.setWidth 64 {value})"))
        whole = size * len(lanes)
        data, view = names[0], views[0]
        if len(lanes) == 2:
            data = f"({'SvebM1b.pair16' if size == 8 else 'Pair32.pair8'} {names[0]} {names[1]})"
            view = f"(Claim.pair{'X' if size == 8 else 'W'} {views[0]} {views[1]})"
        address = f"(baseOf {pre}.g {pre}.sp {step.access[0]} + BitVec.ofInt 64 ({off}))"
        self.data += names
        self.texts[i] = "".join(" " + x for x in names)
        post, target = snap(i + 1), g(i)
        for rt, value in loaded:
            target = f"({target}.setIfInBounds {rt} {value})"
        lines += [
            f"have base{word} : {g(i)}[{step.access[0]}] = {reg} := {base}",
            f"have addr{word} : {address} = {reg} + BitVec.ofNat 64 {off} :=",
            f"  congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}",
            f"have span{word} : SpanAt {Structs.scope_text(self.case)} {address} {whole} {size} := by",
            f"  rw [addr{word}]",
            f"  exact given{k}.span inside{k} (by decide) (by decide) (by decide)",
            f"have perm{word} : ReadOK s {pre}.V {address} {whole} {data} := by",
            f"  rw [addr{word}{f', show {pre}.V = Claim.memory s from {self.memory}' if self.memory else ''}]",
            f"  exact given{k}.load (by decide) {view}",
            f"have write{i} : {post}.g = {target} :="]
        rule = "Transfer.loadX _" if size == 8 else "Transfer.loadW _ (by decide)"
        lines.append("  rfl" if len(lanes) == 2 else
                     f"  congrArg (fun z => {g(i)}.setIfInBounds {lanes[0]} z) ({rule})")
        return lines, loaded


def _lanes(lanes):
    return lanes if isinstance(lanes, tuple) else (lanes,)


def _split(text):
    """`(a) ∨ (b)` or `(a) ∧ (b)`, as compare_value.Chain writes it."""
    if not text.startswith("("):
        return None
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if not depth:
            break
    m = re.fullmatch(r" ([∧∨]) \((.*)\)", text[i+1:], re.S)
    return (m[1], text[1:i], m[2]) if m else None


class _Decided(Exception):
    def __init__(self, block, taken):
        self.block, self.taken = block, taken


class Structs(Flow):
    """The blocks that are reached in one combination."""
    structs = True

    def __init__(self, rows, case, whole):
        self.case, self.whole = case, whole
        self.known = {}
        present = [k for k, there in enumerate(case.present) if there]
        self.given = "".join(f" given{k}" for k in present)
        self.scope = self.scope_text(case)
        while True:
            try:
                super().__init__(rows, case, self._left())
                break
            except _Decided as found:
                self.known[found.block] = found.taken

    @staticmethod
    def scope_text(case):
        names = "".join(f" t{k}" for k, there in enumerate(case.present) if there)
        return f"(scope s{names})"

    def _left(self):
        """The blocks on the paths that the decided branches leave."""
        nodes, wanted = [], {0}
        for node in self.whole.blocks:
            if node.start not in wanted:
                continue
            if node.start in self.known:
                node = replace(node, kind="known", successors=(node.successors[0 if self.known[node.start] else 1],))
            nodes.append(node)
            wanted |= set(node.successors)
        return replace(self.whole, blocks=tuple(nodes))

    def _meet(self):
        # The names of the contents take part in every block, like the registers.
        self.types = {f"t{k}": f"Contents{k}" for k, there in enumerate(self.case.present) if there}
        self.loads = {}
        self.facts = {}
        super()._meet()

    def _loads(self, b):
        self.loads[b] = Loads(self.case, self._origin)
        return self.loads[b]

    def _origin(self, word, reg):
        """The structs that are not there and whose pointer the register can hold at this word. For the message only."""
        holds = {self.order[0]: {p.reg: {k} for k, p in enumerate(self.case.interface.structs) if not self.case.present[k]}}
        for b in self.order:
            node, here = self.nodes[b], dict(holds.get(b, {}))
            for i, step in zip(node.words, node.steps):
                if i == word:
                    return sorted(here.get(reg, ()))
                found = set() if step.access else set().union(*(here.get(r, ()) for r in step.reads))
                here |= {r: found for r in step.writes}
            for j in node.successors:
                to = holds.setdefault(j, {})
                for r, found in here.items():
                    to[r] = to.get(r, set()) | found
        return []

    def _values(self):
        super()._values()
        for b in self.order:
            if self.nodes[b].kind == "known":
                self.facts[b] = self._condition(self.nodes[b], self.out[b])

    def _condition(self, node, done):
        prop, lines = super()._condition(node, done)
        word = node.last
        loads = self.loads[node.start]
        short, used = loads.settle(word, self.rows[word], prop)
        if used:
            ready = lines[-1]
            assert ready.startswith("have ready : ")
            test = ready[len("have ready : "):ready.index(" = decide (")]
            lines = [*lines[:-1], "have raw : " + ready[len("have ready : "):],
                     f"have ready : {test} = decide ({short}) := raw.trans (decide_eq_decide.mpr (iff_of_eq "
                     f"{loads.seen(prop, short, used)}))"]
        if short in ("True", "False") and node.start not in self.known:
            raise _Decided(node.start, short == "True")
        return short, lines

    def _facts(self):
        return "".join(f"(given{k} : Claim.BlockGiven struct{k} s t{k})\n    "
                       for k, there in enumerate(self.case.present) if there)

    def _data(self, node):
        return "".join(self.loads[node.start].texts)

    def _arguments(self, node):
        k = self._body(node)
        path = self.program.paths[k]
        values = iter(self.loads[node.start].data)
        data = {}
        for name in self.program.arguments(path):
            if re.fullmatch(r"(?:d|lo|hi)\d+", name):
                data[name] = next(values)
            elif name.startswith("flags"):
                data[name] = "rfl"
        return "".join(" " + data.get(name, name) for name in self.program.arguments(path))

    def _known(self, node, done, reached):
        b, n, row = node.start, len(node.body), self.rows[node.last]
        _, lines = self.facts[b]
        taken = self.known[b]
        j, = node.successors
        k = self.index[(node.last,), j]
        guard = f"(ready.trans (decide_eq_{str(taken).lower()} {'trivial' if taken else 'not_false'}))"
        if row.tag == "condBranch":
            p = done.flags.word
            guard = (f"(show ∃ nzcv, {reached.out}.fl = some nzcv ∧ condHolds {row.fields[-1]} nzcv = "
                     f"{str(taken).lower()} from\n      ⟨f{p}, {done.held or f'congrArg some flags{p}'}, {guard}⟩)")
        total = "(run1.append run2) (log1.append log2)" if n else "run2 log2"
        return [*lines, "obtain ⟨u2,run2,cur2,snap2,log2⟩ :=",
                f"  path{k}.body l good det s {self.scope} {reached.out} {guard} {reached.state} {reached.cur} {reached.snap}",
                f"exact {self._next(b, j, f'(path{k}.out img {reached.out})', 'cur2', 'snap2')}.after {total} rfl rfl"]

    def emit(self):
        """The case as a theorem on the arguments of the model. Returns its text, value and count."""
        a, case = self.case.interface, self.case
        self.keep, self.exact = preserve_from(self.rows), False
        first = self.order[0]
        pointer = self.out_pointer()
        if pointer:
            word = pointer[0]
            raise Gap(word, self.rows[word].tag, "struct", f"the result is the address {pointer[1]}. Models of structs do not "
                      "see addresses, so this is not supported yet")
        try:
            model, final = self._expression(first, None, self.result)
        except _Long:
            raise Gap(first, self.rows[first].tag, "model",
                      "too many paths share code after an early exit to show the value") from None
        lines, final, _ = shorten(model, final)
        if sum(map(len, lines)) + len(final) > LIMIT:
            raise Gap(first, self.rows[first].tag, "model", "the value is too long to show")
        registers = {x: f"s.regs.gpr[{r}]" for r, x in a.scalar_inputs.items()}
        whole = " ".join(["scalarValue", *case.contents(True), *(registers[a.scalar_inputs[n.reg]] for n in a.numbers)])
        steps = " ".join([f"steps{first}", *self.step_args[first]])
        entry = "".join(f" ({x} := {registers.get(x, x)})" for x in self.names[first])
        zero = {p.reg: f"zero{k}" for k, (p, there) in enumerate(zip(a.structs, case.present, strict=True)) if not there}
        facts = "".join(f" {zero.get(r, 'rfl')}" for r in sorted(self.at[first].values))
        binders = "".join(f" {{t{k} : Contents{k}}}" for k, there in enumerate(case.present) if there)
        given = "".join(f"\n    (given{k} : Claim.BlockGiven struct{k} s t{k})" if there else
                        f"\n    (zero{k} : s.regs.gpr[{a.structs[k].reg}] = 0#64)" for k, there in enumerate(case.present))
        counts = "\n\n".join(self.step_def[b] for b in reversed(self.order))
        defs = "\n\n".join(self.value_def[b] for b in reversed(self.order))
        proofs = "\n\n".join(self._theorem(b) for b in reversed(self.order))
        text = f"""namespace {case.name}
{case.scope}
{defs}

{proofs}

theorem runs {{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}}{binders} {{acc : BitVec {a.result_bits}}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (start : At E (site img 0) s){given}
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) (same : {project(whole, a.result_bits)} = acc) :
    ∃ dst, Run E (stepsOf {whole.removeprefix('scalarValue ')}) s dst ∧
      Recorded plan E {self.scope} (stepsOf {whole.removeprefix('scalarValue ')}) s dst ∧
      dst.regs._PC = E.ret ∧ Done s acc dst := by
  obtain ⟨dst,run,log,stop,post⟩ := block{first} l good det low lr{self.given}{entry} start (startSnap s)
    (fun _ _ _ => rfl){facts}
  refine ⟨dst,run,log,stop,?_⟩
  rw [← same]
  exact post

end {case.name}"""
        return text, [*lines, final], steps, f"namespace {case.name}\n{counts}\nend {case.name}\n"

    def out_pointer(self):
        """A path that returns the address of a struct."""
        for b in self.order:
            node = self.nodes[b]
            if node.kind == "ret":
                names = Loads(self.case).named(self.out[b].values[self.result])
                if names:
                    return node.last, names[0]
        return None


def _choices(interface):
    return [Case(interface, there) for there in
            product(*((True, False) if p.null else (True,) for p in interface.structs))]


def shapes(a):
    """The structs of the certify line and what their fields hold, as Lean text."""
    each = (f"""abbrev parts{k} : List Claim.Part := [{', '.join(f'⟨{f.offset}, {f.size}, {f.count}⟩' for f in p.struct.fields)}]
abbrev struct{k} : Claim.Block := ⟨{p.reg}, {p.struct.size}, {p.struct.align}, parts{k}, {str(p.null).lower()}⟩
abbrev Contents{k} := Claim.Contents parts{k}""" for k, p in enumerate(a.structs))
    return f"""{chr(10).join(each)}
abbrev blocks : List Claim.Block := [{', '.join(f'struct{k}' for k in range(len(a.structs)))}]"""


def reduction(rows, interface, whole):
    """Spec and proof of a function that reads structs."""
    rows, a = tuple(rows), interface
    if whole != program(rows, a.scalar_inputs):
        raise ValueError("stale program or mismatched inputs")
    keep = preserve_from(rows)
    done = [(case, *Structs(rows, case, whole).emit()) for case in _choices(a)]
    names = [f"t{k}" for k in range(len(a.structs))]
    words = [a.scalar_inputs[n.reg] for n in a.numbers]
    outer = {f"t{k}": f"Option Contents{k}" if p.null else f"Contents{k}" for k, p in enumerate(a.structs)}
    binders = "".join(f" ({t} : {outer[t]})" for t in names) + (f" ({' '.join(words)} : BitVec 64)" if words else "")
    choice = [k for k, p in enumerate(a.structs) if p.null]

    def chosen(texts):
        """One text for each case, as a match on the pointers that may be 0."""
        if not choice:
            return texts[0]
        rows = [f"| {', '.join(f'some t{k}' if case.present[k] else 'none' for k in choice)} =>\n" + indent(text, "    ")
                for (case, *_), text in zip(done, texts, strict=True)]
        return f"match {', '.join(f't{k}' for k in choice)} with\n" + "\n".join(rows)

    places = ["xs" + ".2" * k + ".1" for k in range(len(a.structs))]
    registers = [f"s.regs.gpr[{n.reg}]" for n in a.numbers]
    low = [project(r, n.bits) for r, n in zip(registers, a.numbers, strict=True)]
    model = " → ".join([*outer.values(), *(f"BitVec {n.bits}" for n in a.numbers), f"BitVec {a.result_bits}"])
    f = " ".join(["f", *names, *(project(x, n.bits) for x, n in zip(words, a.numbers, strict=True))])
    value = project(" ".join(["scalarValue", *names, *words]), a.result_bits)
    bodies = "\n\n".join(text for _, text, *_ in done)
    count = chosen([f"{case.name}.{steps}" for case, _, _, steps, _ in done])
    result = chosen(["\n".join(lines) for _, _, lines, _, _ in done])
    pattern = ", ".join(f"t{k}" for k in choice)
    arms = []
    for case, *_ in done:
        facts = "".join(f" given.{'2.' * k}1" for k in range(len(a.structs)))
        args = " ".join(["value", *case.contents(True), *registers])
        call = f"{case.name}.runs l good det start{facts} low lr ({args})"
        arms.append(f"  | {', '.join(f'some t{k}' if case.present[k] else 'none' for k in choice)}, given => {call}"
                    if choice else f"  {call}")
    whole_xs = "(" + ", ".join([*names, "()"]) + ")"
    head = f"  match {pattern}, given with\n" if choice else ""
    each = "".join(f" ({t} : {outer[t]})" for t in names)
    return f"""def abi : Certify.StructShape := {a.lean_abi}

{shapes(a)}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec {a.result_bits}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {project(f"g[{a.result}]", a.result_bits)} = acc

abbrev Final (s : State) (value : BitVec 64) : State → Prop := Done s {project("value", a.result_bits)}

/-- What the code computes. -/
def scalarValue{binders} : BitVec 64 :=
{indent(result, "  ")}

{chr(10).join(counts for *_, counts in done)}
def stepsOf{binders} : Nat :=
{indent(count, "  ")}

{bodies}

def steps (s : State) (xs : Claim.Ins blocks) : Nat :=
  stepsOf {' '.join([*places, *registers])}

def Spec (img : Image) (shape : Certify.StructShape) (f : {model}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : Claim.Ins blocks),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s → Claim.All s blocks xs →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps s xs) s dst ∧
      Recorded plan E (Claim.InAreas (Claim.areas s blocks xs)) (steps s xs) s dst ∧
      dst.regs._PC = E.ret ∧ Done s ({' '.join(['f', *places, *low])}) dst

theorem every {{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{f : {model}}}
    (value : ∀{binders}, {value} = {f})
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (start : At E (site img 0) s){each}
    (given : Claim.All s blocks {whole_xs}) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E (stepsOf {' '.join([*names, *registers])}) s dst ∧
      Recorded plan E (Claim.InAreas (Claim.areas s blocks {whole_xs})) (stepsOf {' '.join([*names, *registers])}) s dst ∧
      dst.regs._PC = E.ret ∧ Done s ({' '.join(['f', *names, *low])}) dst :=
{head}{chr(10).join(arms)}

theorem prove (img : Image) (shape : Certify.StructShape) (f : {model})
    (fit : shape = abi) (value : ∀{binders}, {value} = {f}) :
    Spec img shape f :=
  ⟨fit, fun _ _ _ xs l good det start given low lr =>
    every value l good det start {' '.join(places)} given low lr⟩
"""
