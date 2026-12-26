# SPDX-License-Identifier: Apache-2.0
"""Prove a loop that leaves at the first element where a data test holds.

The analysis assigns each live register a role at the loop head and reads the
exit test and the results from the recorded paths. Lean then proves every visit,
both exits and the exact number of steps. What remains is one goal about lists.
"""
from dataclasses import dataclass
import re
from textwrap import indent

from .compose import Gap, compose
from .exit_value import JOIN, LIMIT, N, Joined, Val, Walk, low32, role
from .loop_skeleton import _walk
from .typed_spec import preserve_from


@dataclass(frozen=True)
class Plan:
    program: object
    search: object
    walks: dict       # skip, enter, back, stop, last
    head: tuple       # (register, value) at the loop head
    headed: bool      # the count is tested before the element
    hit: object
    found: str
    last: str
    words: dict       # register contents at the data exit and at the other exits
    cost: str

    @property
    def uses_index(self):
        return bool(re.search(r"\bi\b", self.found))


def _need(p, i, ok, why, *, path=None):
    if not ok:
        raise Gap(i, p.rows[i].tag, "search loop", why, paths=(path,) if path else ())


def _live(p):
    """Registers whose incoming value a visit can read."""
    steps = {st.word: st for b in p.blocks for st in b.steps}
    live = set()
    for path in p.paths:
        if path.kind in ("back", "exit"):
            local = set()
            for i in path.words:
                live |= steps[i].reads - local
                local |= steps[i].writes
    return sorted(live - {30})


def _entry(p, search):
    """Values and facts the declared interface gives at the first instruction."""
    values, origin = {}, {}
    for k, a in enumerate(search.arrays):
        values[a.reg], origin[a.reg] = role("base", k, search=search), "rfl"
    if search.end:
        values[search.bound], origin[search.bound] = role("limit", 0, search=search), "inp.count"
    else:
        values[search.bound], origin[search.bound] = role("len"), "Exit.ofCount inp.count"
    for k, a in enumerate(search.scalars):
        value = (Val(f"(key{k} s)", elem=(f"(key{k} s)", 64)) if a.bits == 64 else
                 Val(f"(raw{k} s)", raw=k))
        values[a.reg], origin[a.reg] = value, "rfl"
    return values, origin


def _head(p, search, enter, back):
    """A register is either unchanged by a visit or moves by one element."""
    drift, _ = _walk(p.rows, back.words)
    result = []
    for r in _live(p):
        _need(p, p.skeleton.head, r in enter.regs, f"X{r} is not set before the loop", path=enter.path)
        value = enter.regs[r]
        if drift[r] == (0, ((r, 1),)):
            result.append((r, value))
            continue
        kind = value.role[0] if value.role else None
        moving = None
        if drift[r] is None or drift[r][1] != ((r, 1),):
            pass  # not a constant step
        elif kind == "base":
            moving = role("cursor", value.role[1], 0, search=search)
        elif kind == "len":
            moving = role("remain")
        elif value.const == 0:
            moving = role("index")
        _need(p, p.skeleton.head, moving is not None,
              f"X{r} changes in the loop, and the tool cannot show that it is an array pointer, a 64-bit index from "
              "zero or the count. Accumulators are not supported in a search. A reduction needs a loop clause. "
              f"T{LIMIT[1:]}", path=back)
        result.append((r, moving))
    return tuple(result)


def _result(p, search, walk):
    """The declared result bits as a term, with its proof from the register fact."""
    r = search.result
    i = walk.path.words[-1]
    _need(p, i, r in walk.regs, f"X{r} holds no known result", path=walk.path)
    v = walk.regs[r]
    if search.result_bits == 64:
        return v.wide, []
    text, rules = low32(v)
    if v.raw is not None:
        rules = [f"← Exit.low32 {v.wide}"]
        text = f"(key{v.raw} s)" if search.scalars[v.raw].bits == 32 else v.wide
    return text, rules


def _pure(p, search, walk, text, what):
    i = walk.path.words[-1]
    _need(p, i, not re.search(r"\bbase\d", text), f"the tool cannot show that {what} is independent of the "
          "address of an array. If the function returns the address of an element, use returns ptr. "
          "If it returns the difference of two pointers, write the function so that it counts an index in the loop "
          "and returns that. "
          f"If it does not return an address, {LIMIT}", path=walk.path)
    _need(p, i, not re.search(r"\braw\d", text), f"the tool cannot show that {what} uses only the declared bits "
          "of the arguments. Check first that each argument is declared with the width that the code uses. "
          f"If it is, {LIMIT}", path=walk.path)


def _at_end(text, values):
    for old, new in values.items():
        text = text.replace(old, new)
    text = text.replace("(BitVec.ofNat 64 0)", "0#64")
    return re.sub(r"\(Exit\.elem \d+ (\(base\d s\)) 0\)", r"\1", text)


def analyze(p, search):
    sk = p.skeleton
    _need(p, 0, sk is not None, "expected a loop")
    _need(p, 0, p == compose(p.rows, inputs=p.inputs), "stale path analysis")
    kinds = {k: [q for q in p.paths if q.kind == k] for k in ("skip", "enter", "back", "exit")}
    _need(p, sk.head, len(kinds["enter"]) == 1 and len(kinds["skip"]) <= 1,
          "expected one way into the loop")
    _need(p, sk.head, len(kinds["back"]) == 1, "expected one data test per visit")
    _need(p, sk.head, len(kinds["exit"]) == 2, "expected one exit on the data and one on the count")
    _need(p, sk.head, all(r < 18 for r in p.writes), "unproved preserved register")
    values, _ = _entry(p, search)
    origin = {r: f"o{r}" for r in values}
    enter = Walk(p, kinds["enter"][0], search, values, origin, body=False).run()
    head = _head(p, search, enter, kinds["back"][0])
    start, facts = dict(head), {r: f"h{r}" for r, _ in head}
    walks = {"enter": enter}
    if kinds["skip"]:
        walks["skip"] = Walk(p, kinds["skip"][0], search, values, origin, body=False).run()

    def visit(path, hit=None):
        return Walk(p, path, search, start, facts, hit, body=True).run()

    back = visit(kinds["back"][0])
    for r, v in head:
        now = back.regs[r]
        want = role(*v.role[:2], 1, search=search) if v.role and v.role[0] in (
            "cursor", "index", "remain") else v
        _need(p, back.path.words[-1], now.wide == want.wide,
              f"the tool cannot show that X{r} changes by exactly one element per visit or stays the same. Check that "
              f"the element type in your certify line fits the step in the code. If that is right, {LIMIT}",
              path=back.path)
    test = back.path.words[0]
    _need(p, test, len(back.tests) == 1, "expected exactly one data test per visit", path=back.path)
    i, seen, truth = back.tests[0]
    hit = seen.negate() if truth else seen
    text = str(hit)
    _pure(p, search, back, text, "the exit test")
    _need(p, i, not re.search(r"\bi\b|xs\.length", text), "the tool cannot show that the exit test is independent of "
          "the position and of the number of elements. Check that it compares only the element and the other "
          f"arguments. If that is right, {LIMIT}", path=back.path)
    _need(p, i, re.search(r"\b[xy]\b", text), "the exit test does not read an element", path=back.path)
    exits = [visit(q) for q in kinds["exit"]]
    ends = [w for w in exits if any(end for _, end, _ in w.counts)]
    _need(p, sk.head, len(ends) == 1, "expected one exit where the count is used up")
    last, = ends
    stop, = (w for w in exits if w is not last)
    headed = not last.tests
    ahead = int(not headed)
    _need(p, back.path.words[-1], [(e, a) for _, e, a in back.counts] == [(False, ahead)],
          "the tool cannot show that each visit tests the count exactly once, either before it reads the element or "
          "after the test of the element. Check that the loop does not end before it has compared the last element. "
          f"If that is right, {LIMIT}", path=back.path)
    _need(p, last.path.words[-1], [(e, a) for _, e, a in last.counts] == [(True, ahead)],
          "expected one count test at the final exit", path=last.path)
    _need(p, stop.path.words[-1], [(e, a) for _, e, a in stop.counts] == ([(False, 0)] if headed else []),
          "unexpected count test on the data exit", path=stop.path)
    for w, want in ((stop, hit), *(() if headed else ((last, hit.negate()),))):
        answers = [t if ok else t.negate() for _, t, ok in w.tests]
        _need(p, w.path.words[-1], answers == [want], "exits disagree about the data test", path=w.path)
    _need(p, sk.head, headed == ("skip" not in walks), "the loop tests the count twice before the first element")
    walks.update(back=visit(back.path, hit), stop=visit(stop.path, hit), last=visit(last.path, hit))
    found, _ = _result(p, search, walks["stop"])
    final, _ = _result(p, search, walks["last"])
    final = final.replace("(i+1)", N)
    if headed:
        final = re.sub(r"\bi\b", N, final)
    element = re.search(r"\b[xy]\b", final)
    if element:
        # The failed test may pin the element, as in a search for a nonzero value.
        miss = hit.negate()
        _need(p, last.path.words[-1], not isinstance(miss, Joined) and miss.rel == "eq" and miss.left == element[0] and
              re.fullmatch(r"\d+#\d+", miss.right), "the tool cannot show that the value returned after "
              "a full search without a match is independent of the last element. Check that the function then returns "
              f"a value that does not depend on any element. If it does, {LIMIT}", path=last.path)
        final = final.replace(miss.left, miss.right) if final == miss.left else final
        c = int(miss.right.split("#")[0])
        final = re.sub(rf"\(BitVec\.setWidth 32 {re.escape(miss.right)}\)", f"{c}#32", final)
        final = re.sub(rf"\b{miss.left}\b", miss.right, final)
    _need(p, last.path.words[-1], not re.search(r"\bi\b", final),
          "the tool cannot show what the function returns after a full search without a match. Check that it then "
          "returns a fixed number, a number argument, the number of elements, or a value computed only from these. "
          "With returns ptr it must return the end of the array, or null if the certify line says or null. "
          f"If it does, {LIMIT}", path=last.path)
    words = {"stop": found, "last": final}
    if search.pointer is None:
        _pure(p, search, walks["stop"], found, "the returned value")
        _pure(p, search, walks["last"], final, "the final value")
    else:
        k = search.pointer
        here = role("cursor", k, 0, search=search).wide
        end = "0#64" if search.null else role("limit", k, search=search).wide
        for w, text, want, what in ((stop, found, here, "the address of the matching element"),
                                    (last, final, end, "null" if search.null else "the end of the array")):
            _need(p, w.path.words[-1], text == want, f"expected the result to be {what}, found {text}",
                  path=w.path)
        found, final = ("(some i)", "none") if search.null else ("i", N)
    if "skip" in walks:
        empty, _ = _result(p, search, walks["skip"])
        if search.pointer is None:
            _pure(p, search, walks["skip"], empty, "the value for empty input")
        zero = {N: "0"}
        _need(p, sk.guard, _at_end(empty, zero) == _at_end(words["last"], zero),
              f"for empty input the tool found {empty}, for a full search without a match {words['last']}, and it "
              "cannot show that these are the same value. A search that returns another value for empty input is not "
              f"supported. If the two are the same, {LIMIT}",
              path=walks["skip"].path)
    order = ("enter", "back", "stop", "last") if headed else ("skip", "enter", "back", "stop", "last")
    costs = " ".join(str(walks[k].path.cost) for k in order)
    name = "headSteps" if headed else "steps"
    return Plan(p, search, walks, head, headed, hit, found, final, words, f"Exit.{name} {costs}")


# Lean source


def _types(plan):
    s = plan.search
    lines = []
    for k, a in enumerate(s.arrays):
        lines.append(f"abbrev base{k} (s : State) := s.regs.gpr[{a.reg}]")
    for k, a in enumerate(s.scalars):
        if a.bits == 64:
            lines.append(f"abbrev key{k} (s : State) := s.regs.gpr[{a.reg}]")
        else:
            lines.append(f"abbrev raw{k} (s : State) := s.regs.gpr[{a.reg}]")
            lines.append(f"abbrev key{k} (s : State) := (s.regs.gpr[{a.reg}]).extractLsb' 0 {a.bits}")
    binders = " ".join(f"({v} : List (BitVec {8*a.width}))" for v, a in zip(s.lists, s.arrays))
    spans = [f"(∃ i < {a.width} * {N}, q = base{k} s + BitVec.ofNat 64 i)"
             for k, a in enumerate(s.arrays)]
    count = (f"s.regs.gpr[{s.bound}] = Exit.elem {s.arrays[0].width} (base0 s) {N}" if s.end else
             f"s.regs.gpr[{s.bound}].toNat = {N}")
    fields = [f"count : {count}"]
    if len(s.arrays) == 2:
        fields.append("same : xs.length = ys.length")
    for k, (v, a) in enumerate(zip(s.lists, s.arrays)):
        fields += [f"low{k} : (base{k} s).toNat + {a.width} * {N} ≤ 2^55",
                   f"aligned{k} : (base{k} s).toNat % {a.width} = 0",
                   f"read{k} : ∀ i (hi : i < {v}.length),",
                   f"  ReadOK s (initial s).V (Exit.elem {a.width} (base{k} s) i) {a.width} {v}[i]"]
    implicit = " ".join(f"{{{v} : List (BitVec {8*a.width})}}" for v, a in zip(s.lists, s.arrays))
    names = " ".join(s.lists)
    used = f"(xs : List (BitVec {8*s.arrays[0].width}))"
    out = "\n".join(lines) + f"""

def dataScope (s : State) {used} (q : BitVec 64) : Prop :=
  {(chr(10) + '    ∨ ').join(spans)}

structure Input (s : State) {binders} : Prop where
""" + indent("\n".join(fields), "  ") + f"""

theorem Input.bounded {{s : State}} {implicit} (inp : Input s {names}) : {N} < 2^64 := by
  have := inp.low0
  omega
"""
    for k, a in enumerate(s.arrays):
        side = "" if len(s.arrays) == 1 else ("Or.inl " if k == 0 else "Or.inr ")
        out += f"""
theorem Input.inside{k} {{s : State}} {implicit} (inp : Input s {names})
    {{i : Nat}} (hi : i < {N}) :
    SpanAt {s.scope} (Exit.elem {a.width} (base{k} s) i) {a.width} {a.width} :=
  Exit.elem_span ⟨inp.low{k}, inp.aligned{k}, fun j h => {side}⟨j,h,rfl⟩⟩ hi
"""
    keep = preserve_from(plan.program.rows)
    bits = s.result_bits
    value = f"g[{s.result}]" if bits == 64 else f"g[{s.result}].extractLsb' 0 32"
    meaning = "value"
    if s.pointer is not None:
        meaning = (f"Exit.{'place' if s.null else 'elem'} {s.arrays[s.pointer].width} "
                   f"(base{s.pointer} s) value")
    head = " ∧ ".join(["Same s g", *(f"g[{r}] = {v.wide}" for r, v in plan.head)])
    return out + f"""
def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (value : {s.range}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {value} = {meaning}

/-- Registers before visit `i`. `Exit.earlier` adds that all earlier elements failed the test. -/
def Head (s : State) {used} (i : Nat) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    {head}
"""


def _saved(walk, body):
    rules = []
    for eq, dest in reversed(walk.writes):
        rules.append(eq)
        rules += [f"Scalar.kept (r := {r}) (j := j) _ hj (by omega)" for r in reversed(dest)]
    lines = [f"have saved : Same s {walk.state}.g := by", "  intro j hj high"]
    if rules:
        lines.append(f"  rw [{', '.join(rules)}]")
    return [*lines, "  exact kept j hj high" if body else "  rfl"]


def _bounded(text):
    """Give register bounds directly. The default search would try every hypothesis."""
    return re.sub(r"((?:\b\w+\.)*\b(?:g|gpr))\[(\d+)\]", r"(\1[\2]'(by decide))", text)


def _same_program(p, path):
    """Stop at once if the imported paths describe other instructions than this plan."""
    at = ", ".join(map(str, path.words))
    words = ", ".join(f"{p.rows[i].word:#010x}" for i in path.words)
    return [f"first | (have listed : [{at}].map listing.words = [{words}] := by decide +kernel",
            "         clear listed)",
            '      | fail "the recorded paths belong to another program"']


def _visit(plan, kind):
    """One path as a theorem on its boundary states."""
    p, s, w = plan.program, plan.search, plan.walks[kind]
    path, ns = w.path, f"path{p.paths.index(w.path)}"
    body = kind in ("back", "stop", "last")
    args = []
    if path.returns:
        args.append("(low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)")
    if kind == "skip":
        args.append(f"(edge : {N} = 0)")
    elif kind == "enter" and not plan.headed:
        args.append(f"(edge : 0 < {N})")
    elif body:
        relation = {"back": f"i < {N}" if plan.headed else f"i+1 < {N}", "stop": f"i < {N}",
                    "last": f"i = {N}" if plan.headed else f"i+1 = {N}"}[kind]
        args.append(f"(i : Nat) (edge : {relation})")
        if w.tests:
            for k, a in enumerate(s.arrays):
                at = f"(Exit.elem {a.width} (base{k} s) i)"
                v = "xy"[k]
                args += [f"({v} : BitVec {8*a.width}) (inside{k} : SpanAt {s.scope} {at} {a.width} {a.width})",
                         f"(read{k} : ReadOK s (initial s).V {at} {a.width} {v})"]
            args.append(f"(datum : {plan.hit} = {str(kind == 'stop').lower()})")
    names = " ".join(s.lists)
    if body:
        lines = [f"rintro u start ⟨g,snap,kept,{','.join(f'e{r}' for r, _ in plan.head)}⟩",
                 "let t : StateSnap := { initial s with g := g }",
                 *(f"have h{r} : t.g[{r}] = {v.wide} := e{r}" for r, v in plan.head)]
        pre = "(Head s xs i)"
    else:
        values, proofs = _entry(p, s)
        lines = ["intro u start snap", "let t := initial s",
                 *(f"have o{r} : t.g[{r}] = {v.wide} := {proofs[r]}" for r, v in values.items())]
        pre = "(atSnap s (initial s))"
    actual = " ".join(w.values.get(a, a) for a in p.arguments(path))
    weak = "⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩"
    if path.returns:
        text, rules = _result(p, s, w)
        want = plan.words["stop" if kind == "stop" else "last"]
        fact = w.fact(s.result)
        lines += w.lines + _saved(w, body)
        if s.result_bits == 32:
            lines += [f"have value : {w.state}.g[{s.result}].extractLsb' 0 32 = {want} := by",
                      f"  rw [Exit.low32, {fact}]"]
            if rules:
                lines.append(f"  simp only [{', '.join(rules)}]")
        else:
            lines += [f"have value : {w.state}.g[{s.result}] = {want} := by", f"  rw [{fact}]"]
        if text != want:
            lines += ["  " + x for x in _bridge(plan, kind)]
        lines += [f"refine {ns}.finish l good det s {s.scope} t {actual} (Run.refl E u) ?_ start snap low lr",
                  "  (saved 30 (by decide) (by decide)) ?_",
                  "· exact ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
                  f"· intro dst h; exact ⟨{w.state}.g,{weak},saved,value⟩"]
        post = f"(site img {path.words[0]}) {pre} (Done s {plan.found if kind == 'stop' else plan.last})"
        contract = f"Loop.ReturnedN plan E {s.scope} {path.cost}"
    else:
        ends = []
        for r, v in plan.head:
            fact = w.fact(r)
            if not body and v.role and v.role[0] == "cursor":
                arr = v.role[1]
                fact = f"{fact}.trans (Exit.elem_zero {s.arrays[arr].width} (base{arr} s))"
            ends.append(fact)
        lines += w.lines + _saved(w, body)
        lines += [f"obtain ⟨v,ran,cursor,h,log⟩ := {ns}.body l good det s {s.scope} t {actual} u start snap",
                  f"exact ⟨v,ran,cursor,⟨{w.state}.g,{weak},saved,{','.join(ends)}⟩,log⟩"]
        site = f"(site img {p.skeleton.head})"
        first = f"(site img {path.words[0]})" if path.words else site
        post = f"{first} {site} {pre} (Head s xs {'(i+1)' if body else '0'})"
        contract = f"RecordedContractN plan E {s.scope} {path.cost}"
    head = "\n    ".join(["(l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)",
                          f"(inp : Input s {names})", *args])
    if path.words:
        lines = [*_same_program(p, path), *lines]
    return f"theorem {kind}Path {head} :\n    {contract}\n      {post} := by\n" + indent(_bounded("\n".join(lines)), "  ") + "\n"


def _bridge(plan, kind):
    """The recorded value and the uniform final value agree at this boundary."""
    if kind == "skip":
        return ["first | (simp [edge]; done) | (rw [edge]; exact Exit.elem_zero _ _)"]
    miss = plan.hit.negate()
    steps = []
    if re.search(r"\b[xy]\b", _result(plan.program, plan.search, plan.walks[kind])[0]):
        steps += [f"have pinned : {miss.left} = {miss.right} := eq_of_beq ({miss.flip('datum')})",
                  "rw [pinned]"]
    else:
        steps += ["rw [edge]"]
    return [*steps[:-1], f"first | ({steps[-1]}; done) | ({steps[-1]}; rfl)"]


def _lambda(plan, text, binders):
    """Rename machine-side atoms to the names bound in a list function."""
    for k in range(len(plan.search.scalars)):
        text = text.replace(f"(key{k} s)", f"k{k}")
    for old, new in binders.items():
        text = re.sub(rf"\b{old}\b", new, text)
    return text


def _outer(text):
    """Drop one redundant pair of parentheses around a whole term."""
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        for j, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if not depth:
                return text[1:-1] if j == len(text) - 1 else text
    return text


def _value_goal(plan):
    """The list equation left to the author, and its link to the general theorem."""
    s = plan.search
    two = len(s.arrays) == 2
    hit = _outer(_lambda(plan, str(plan.hit), {}))
    found = _outer(_lambda(plan, plan.found, {}))
    last = _lambda(plan, plan.last, {})
    # The general theorem sees one list. Two arrays become a list of pairs.
    pair = {"x": "p.1", "y": "p.2"} if two else {}
    item = "p" if two else "x"
    test = f"(fun {item} => {_outer(_lambda(plan, str(plan.hit), pair))})"
    general = f"(fun i {item} => {_outer(_lambda(plan, plan.found, pair))})"
    zs = "(xs.zip ys)" if two else "xs"
    outcome = f"Exit.outcome {test} {general} {last} {zs}"
    at = f"({zs}.findIdx {test})"
    if not plan.uses_index:
        binder = "x y" if two else "x"
        rule = "first2" if two else "first"
        args = f"(fun {binder} => {hit}) (fun {binder} => {found}) {last} {' '.join(s.lists)}"
        return test, general, last, zs, f"Exit.{rule} {args}", f"Exit.outcome_{rule} {args}"
    if re.search(r"\b[xy]\b", plan.found):
        return test, general, last, zs, outcome, "rfl"
    if s.null:
        value = f"({zs}.findIdx? {test})"
        return test, general, last, zs, value, f"Exit.outcome_search {test} {zs}"
    value = _lambda(plan, plan.found, {"i": at})
    length = "len" if two else "rfl"
    if last == _lambda(plan, plan.found, {"i": N}):
        return (test, general, last, zs, value,
                f"Exit.outcome_position {test} (fun i => {found}) {zs} {length}")
    return (test, general, last, zs, f"(if {at} < {N} then {value} else {last})",
            f"Exit.outcome_index {test} (fun i => {found}) {last} {zs} {length}")


def _prove(plan):
    p, s = plan.program, plan.search
    two = len(s.arrays) == 2
    test, general, last, zs, goal, link = _value_goal(plan)
    keys = [f"k{k}" for k in range(len(s.scalars))]
    actual = [f"(key{k} s)" for k in range(len(s.scalars))]
    binders = " ".join(f"({v} : List (BitVec {8*a.width}))" for v, a in zip(s.lists, s.arrays))
    kbind = "".join(f" ({k} : BitVec {a.bits})" for k, a in zip(keys, s.scalars))
    names = " ".join(s.lists)

    def at(text):
        for k, term in zip(keys, actual):
            text = re.sub(rf"\b{k}\b", term, text)
        return text

    apply = " ".join([names, *(["inp.same"] if two else []), *actual])
    # The address alone would allow a wrong position: addresses wrap around at 2^64.
    result = f"(f {' '.join([names, *actual])})"
    inside, proved = "", "exact joined s start (startSnap s)"
    if s.pointer is not None:
        inside = f" ∧\n        {s.inside(result[1:-1], N)}"
        rules = f"[← value {apply}{', ← len' if two else ''}]"
        proved = "\n    ".join([
            "obtain ⟨dst, run, log, pc, done⟩ := joined s start (startSnap s)",
            "refine ⟨dst, run, log, pc, done, ?_⟩",
            *([f"rw {rules}", "intro i found", "exact (List.findIdx?_eq_some_iff_findIdx_eq.mp found).1"]
              if s.null else [f"rw {rules}", "exact List.findIdx_le_length"])])

    given = "xs.length = ys.length → " if two else ""
    forall = f"∀ {names}{'' if two else ''.join(' ' + k for k in keys)}, {given}" + (
        f"∀ {' '.join(keys)}, " if keys and two else "")
    cost = " ".join([names, *actual])
    shared = "l good det inp"

    def body(kind, intro):
        path = plan.walks[kind].path
        ends = " low lr" if path.returns else ""
        lines = [intro]
        if two:
            lines += ["have hx : i < xs.length := by rw [len] at hi; omega",
                      "have hy : i < ys.length := by have := inp.same; omega",
                      "rw [List.getElem_zip] at datum" + (
                          " ⊢" if kind == "stop" and re.search(r"\b[xy]\b", plan.found) else "")]
        else:
            lines += ["have hx : i < xs.length := by omega"]
        edge = "(by rw [len] at hi; exact hi)" if two else "hi"
        elems = []
        for k, v in enumerate(s.lists):
            h = "hx" if k == 0 else "hy"
            elems.append(f"({v}[i]'{h}) (inp.inside{k} hx) (inp.read{k} i {h})")
        lines.append(f"exact {kind}Path {shared}{ends} i {edge} {' '.join(elems)} datum")
        return "\n".join(lines)

    head = "(Head s xs) (Done s)"
    args = f"{zs} {at(test)} {at(general)} {at(last)} {head}"
    length = "(by rw [len] at empty; exact empty)" if two else "empty"
    cases = []
    if plan.headed:
        cases.append(f"exact enterPath {shared}")
    else:
        cases.append(f"intro empty\nexact skipPath {shared} low lr {length}")
        cases.append(f"intro empty\nexact enterPath {shared} {length}")
    cases.append(body("back", "intro i hi datum"))
    cases.append(body("stop", "intro i hi datum"))
    if plan.headed:
        end = f"{zs}.length"
        cases.append(f"exact lastPath {shared} low lr {end} {'len' if two else 'rfl'}")
    else:
        cases.append(body("last", "intro i hi datum"))
    rule = "headed" if plan.headed else "guarded"
    tactics = "\n".join("· " + indent(c, "  ")[2:] for c in cases)
    # State the cost over the paired list without touching lengths in the result.
    cost_step = (f"  rw [show steps {cost} = {plan.cost} {zs}.length ({zs}.findIdx {at(test)}) from by\n"
                 "    unfold steps; rw [len]]" if two else "  unfold steps")
    zipped = """
  have len : (xs.zip ys).length = xs.length := by
    rw [List.length_zip, inp.same, Nat.min_self]""" if two else ""
    return f"""def steps {binders}{kbind} : Nat :=
  {plan.cost} {N} ({zs}.findIdx {test})

def Spec (img : Image) (shape : Certify.ExitShape) (f : {s.domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) {binders},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    Input s {names} → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps {cost}) s dst ∧
      Recorded plan E {s.scope} (steps {cost}) s dst ∧
      dst.regs._PC = E.ret ∧ Done s {result} dst{inside}

theorem prove (img : Image) (shape : Certify.ExitShape) (f : {s.domain})
    (fit : shape = abi)
    (value : {forall}{goal} = f {' '.join([names, *keys])}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s {names} l good det start inp low lr{zipped}
  have eq : Exit.outcome {at(test)} {at(general)} {at(last)} {zs} = f {' '.join([names, *actual])} :=
    ({at(link)}).trans (value {apply})
  suffices joined : Loop.ReturnedN plan E {s.scope} (steps {cost})
      (site img 0) (atSnap s (initial s)) (Done s (Exit.outcome {at(test)} {at(general)} {at(last)} {zs})) by
    rw [eq] at joined
    {proved}
{cost_step}
  refine Exit.{rule} (plan := plan) (E := E) (scope := {s.scope})
    (pc := site img 0) (head := site img {p.skeleton.head}) (pre := atSnap s (initial s))
    {args} {' '.join('?_' for _ in cases)}
{indent(tactics, '  ')}
"""


def emit_reduction(plan):
    s = plan.search
    binders = " ".join(f"{{{v} : List (BitVec {8*a.width})}}" for v, a in zip(s.lists, s.arrays))
    order = ("enter", "back", "stop", "last") if plan.headed else ("skip", "enter", "back", "stop", "last")
    paths = "\n".join(_visit(plan, kind) for kind in order)
    # A CSEL behind either exit can use a joined test, too.
    joins = f"{JOIN}\n" if re.search(r"\bjoined(And|Or)\b", paths) else ""
    # A path uses a small part of this budget.
    return f"""set_option linter.unusedVariables false
set_option maxHeartbeats 400000

{_types(plan)}
{joins}section
variable {{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {binders}

{paths}
end

def abi : Certify.ExitShape := {s.lean_abi}

{_prove(plan)}"""
